;; Exact Myers diff for makefun-diff, in WebAssembly (written by hand in WAT).
;; Same algorithm as the reference: intern lines, prefix/suffix trim, greedy Myers
;; (deletion tie-break, no pruning), V-based backtrack, patch formatting per spec.
;; All text handling is on UTF-8 bytes (the generator's texts are ASCII).
(module
  (memory (export "memory") 1)
  (global $heap (mut i32) (i32.const 1024))
  (global $old_ptr (mut i32) (i32.const 0))
  (global $new_ptr (mut i32) (i32.const 0))
  (global $out_ptr (mut i32) (i32.const 0))
  (global $vptr (mut i32) (i32.const 0))
  (global $vcap (mut i32) (i32.const 0)) ;; max depth+1 the V buffer holds

  ;; ---- heap ----
  (func $alloc (export "alloc") (param $n i32) (result i32)
    (local $p i32) (local $need i32)
    ;; align heap to 8
    (global.set $heap (i32.and (i32.add (global.get $heap) (i32.const 7)) (i32.const -8)))
    (local.set $p (global.get $heap))
    (global.set $heap (i32.add (global.get $heap) (local.get $n)))
    ;; grow memory if needed
    (local.set $need (i32.div_u (i32.add (global.get $heap) (i32.const 65535)) (i32.const 65536)))
    (if (i32.gt_u (local.get $need) (memory.size))
      (then (drop (memory.grow (i32.sub (local.get $need) (memory.size))))))
    (local.get $p))
  (func $set_heap (export "set_heap") (param $p i32)
    (global.set $heap (local.get $p)))
  (func $out_ptr (export "out_ptr") (result i32) (global.get $out_ptr))

  ;; ---- decimal output ----
  ;; write unsigned decimal of $v at $dst, return new dst
  (func $write_u32 (param $dst i32) (param $v i32) (result i32)
    (local $tmp i32) (local $n i32) (local $d i32) (local $i i32)
    (local.set $tmp (call $alloc (i32.const 16)))
    (local.set $n (i32.const 0))
    (if (i32.eqz (local.get $v))
      (then (i32.store8 (local.get $dst) (i32.const 48)) (return (i32.add (local.get $dst) (i32.const 1)))))
    (block $done
      (loop $lp
        (br_if $done (i32.eqz (local.get $v)))
        (i32.store8 (i32.add (local.get $tmp) (local.get $n))
          (i32.add (i32.const 48) (i32.rem_u (local.get $v) (i32.const 10))))
        (local.set $n (i32.add (local.get $n) (i32.const 1)))
        (local.set $v (i32.div_u (local.get $v) (i32.const 10)))
        (br $lp)))
    (local.set $i (local.get $n))
    (block $done2
      (loop $lp2
        (br_if $done2 (i32.eqz (local.get $i)))
        (local.set $i (i32.sub (local.get $i) (i32.const 1)))
        (local.set $d (i32.add (local.get $dst) (i32.sub (local.get $n) (i32.add (local.get $i) (i32.const 1)))))
        (i32.store8 (local.get $d) (i32.load8_u (i32.add (local.get $tmp) (local.get $i))))
        (br $lp2)))
    (i32.add (local.get $dst) (local.get $n)))

  ;; ---- hashing: FxHash over bytes ----
  (func $hash_line (param $ptr i32) (param $len i32) (result i64)
    (local $h i64) (local $i i32) (local $w i64)
    (local.set $h (i64.const 0xcbf29ce484222325))
    (local.set $i (i32.const 0))
    ;; 8-byte words
    (block $done
      (loop $lp
        (br_if $done (i32.gt_u (i32.add (local.get $i) (i32.const 8)) (local.get $len)))
        (local.set $w (i64.load (i32.add (local.get $ptr) (local.get $i))))
        (local.set $h (i64.mul (i64.xor (i64.rotl (local.get $h) (i64.const 5)) (local.get $w))
                                (i64.const 0x517cc1b727220a95)))
        (local.set $i (i32.add (local.get $i) (i32.const 8)))
        (br $lp)))
    ;; tail bytes
    (block $done2
      (loop $lp2
        (br_if $done2 (i32.ge_u (local.get $i) (local.get $len)))
        (local.set $h (i64.mul (i64.xor (i64.rotl (local.get $h) (i64.const 5))
                                        (i64.extend_i32_u (i32.load8_u (i32.add (local.get $ptr) (local.get $i)))))
                                (i64.const 0x517cc1b727220a95)))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $lp2)))
    ;; mix length
    (local.set $h (i64.mul (i64.xor (local.get $h) (i64.extend_i32_u (local.get $len)))
                            (i64.const 0x517cc1b727220a95)))
    (local.get $h))

  ;; byte equality of two spans
  (func $bytes_eq (param $p1 i32) (param $p2 i32) (param $len i32) (result i32)
    (local $i i32)
    (local.set $i (i32.const 0))
    (block $done
      (loop $lp
        (br_if $done (i32.gt_u (i32.add (local.get $i) (i32.const 8)) (local.get $len)))
        (if (i64.ne (i64.load (i32.add (local.get $p1) (local.get $i)))
                     (i64.load (i32.add (local.get $p2) (local.get $i))))
          (then (return (i32.const 0))))
        (local.set $i (i32.add (local.get $i) (i32.const 8)))
        (br $lp)))
    (block $done2
      (loop $lp2
        (br_if $done2 (i32.ge_u (local.get $i) (local.get $len)))
        (if (i32.ne (i32.load8_u (i32.add (local.get $p1) (local.get $i)))
                     (i32.load8_u (i32.add (local.get $p2) (local.get $i))))
          (then (return (i32.const 0))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $lp2)))
    (i32.const 1))

  ;; ---- tokenize: spans = (start,end) i32 pairs; returns line count ----
  (func $tokenize (param $ptr i32) (param $len i32) (param $spans i32) (result i32)
    (local $i i32) (local $start i32) (local $n i32)
    (local.set $i (i32.const 0))
    (local.set $start (i32.const 0))
    (local.set $n (i32.const 0))
    (block $done
      (loop $lp
        (br_if $done (i32.ge_u (local.get $i) (local.get $len)))
        (if (i32.eq (i32.load8_u (i32.add (local.get $ptr) (local.get $i))) (i32.const 10))
          (then
            (i32.store (i32.add (local.get $spans) (i32.mul (local.get $n) (i32.const 8))) (local.get $start))
            (i32.store (i32.add (local.get $spans) (i32.add (i32.mul (local.get $n) (i32.const 8)) (i32.const 4)))
              (i32.add (local.get $i) (i32.const 1)))
            (local.set $n (i32.add (local.get $n) (i32.const 1)))
            (local.set $start (i32.add (local.get $i) (i32.const 1)))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $lp)))
    (if (i32.lt_u (local.get $start) (local.get $len))
      (then
        (i32.store (i32.add (local.get $spans) (i32.mul (local.get $n) (i32.const 8))) (local.get $start))
        (i32.store (i32.add (local.get $spans) (i32.add (i32.mul (local.get $n) (i32.const 8)) (i32.const 4)))
          (local.get $len))
        (local.set $n (i32.add (local.get $n) (i32.const 1)))))
    (local.get $n))

  ;; ---- interning state (globals, set up by solve) ----
  ;; table: tableSize entries * 16 bytes: i64 hash, i32 id+1, i32 pad. 0 id+1 = empty.
  (global $table (mut i32) (i32.const 0))
  (global $tmask (mut i32) (i32.const 0))
  ;; per-id spans: idBuf (0=old,1=new), idStart, idEnd (i32 arrays)
  (global $id_buf (mut i32) (i32.const 0))
  (global $id_start (mut i32) (i32.const 0))
  (global $id_end (mut i32) (i32.const 0))
  (global $next_id (mut i32) (i32.const 0))

  ;; intern one text's lines; spans -> ids (i32 array). Returns nothing.
  (func $intern (param $textPtr i32) (param $bufId i32) (param $spans i32) (param $n i32) (param $ids i32)
    (local $i i32) (local $s i32) (local $e i32) (local $h i64) (local $idx i32)
    (local $slot i32) (local $id i32) (local $p2 i32)
    (local.set $i (i32.const 0))
    (block $done
      (loop $lp
        (br_if $done (i32.ge_u (local.get $i) (local.get $n)))
        (local.set $s (i32.load (i32.add (local.get $spans) (i32.mul (local.get $i) (i32.const 8)))))
        (local.set $e (i32.load (i32.add (local.get $spans) (i32.add (i32.mul (local.get $i) (i32.const 8)) (i32.const 4)))))
        (local.set $h (call $hash_line (i32.add (local.get $textPtr) (local.get $s))
                                       (i32.sub (local.get $e) (local.get $s))))
        (local.set $idx (i32.and (i32.wrap_i64 (local.get $h)) (global.get $tmask)))
        (block $found
          (loop $probe
            (local.set $slot (i32.add (global.get $table) (i32.mul (local.get $idx) (i32.const 16))))
            ;; empty slot?
            (if (i32.eqz (i32.load (i32.add (local.get $slot) (i32.const 8))))
              (then
                (local.set $id (global.get $next_id))
                (global.set $next_id (i32.add (local.get $id) (i32.const 1)))
                (i64.store (local.get $slot) (local.get $h))
                (i32.store (i32.add (local.get $slot) (i32.const 8)) (i32.add (local.get $id) (i32.const 1)))
                (i32.store (i32.add (global.get $id_buf) (i32.mul (local.get $id) (i32.const 4))) (local.get $bufId))
                (i32.store (i32.add (global.get $id_start) (i32.mul (local.get $id) (i32.const 4))) (local.get $s))
                (i32.store (i32.add (global.get $id_end) (i32.mul (local.get $id) (i32.const 4))) (local.get $e))
                (br $found)))
            ;; occupied: same hash?
            (if (i64.eq (i64.load (local.get $slot)) (local.get $h))
              (then
                (local.set $id (i32.sub (i32.load (i32.add (local.get $slot) (i32.const 8))) (i32.const 1)))
                ;; verify bytes against stored span
                (local.set $p2 (i32.add
                  (if (result i32) (i32.eqz (i32.load (i32.add (global.get $id_buf) (i32.mul (local.get $id) (i32.const 4)))))
                    (then (global.get $old_ptr)) (else (global.get $new_ptr)))
                  (i32.load (i32.add (global.get $id_start) (i32.mul (local.get $id) (i32.const 4))))))
                (if (call $bytes_eq (i32.add (local.get $textPtr) (local.get $s)) (local.get $p2)
                                   (i32.sub (local.get $e) (local.get $s)))
                  (then (br $found)))))
            (local.set $idx (i32.and (i32.add (local.get $idx) (i32.const 1)) (global.get $tmask)))
            (br $probe)))
        (i32.store (i32.add (local.get $ids) (i32.mul (local.get $i) (i32.const 4))) (local.get $id))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $lp))))

  ;; ---- Myers ----
  ;; V buffer: dense rows, row d at offset d*d (i32), length d+1, value x or -1.
  (func $vrow (param $d i32) (result i32)
    (i32.add (global.get $vptr) (i32.mul (i32.mul (local.get $d) (local.get $d)) (i32.const 4))))
  (func $v_ensure (param $d i32)
    ;; ensure capacity for depth d: need (d+1)^2 entries
    (local $need i32) (local $ncap i32) (local $nptr i32)
    (local.set $need (i32.mul (i32.add (local.get $d) (i32.const 1)) (i32.add (local.get $d) (i32.const 1))))
    (if (i32.gt_u (local.get $need) (i32.mul (global.get $vcap) (global.get $vcap)))
      (then
        (local.set $ncap (i32.const 1024))
        (block $big
          (loop $lp
            (br_if $big (i32.ge_u (i32.mul (local.get $ncap) (local.get $ncap)) (local.get $need)))
            (local.set $ncap (i32.mul (local.get $ncap) (i32.const 2)))
            (br $lp)))
        (local.set $nptr (call $alloc (i32.mul (i32.mul (local.get $ncap) (local.get $ncap)) (i32.const 4))))
        (if (i32.gt_u (global.get $vcap) (i32.const 0))
          (then (memory.copy (local.get $nptr) (global.get $vptr)
                             (i32.mul (i32.mul (global.get $vcap) (global.get $vcap)) (i32.const 4)))))
        (global.set $vptr (local.get $nptr))
        (global.set $vcap (local.get $ncap)))))

  ;; runs buffer: pairs (kind i32, count i32), emitted reversed then reversed by caller.
  (global $runs (mut i32) (i32.const 0))
  (global $runs_len (mut i32) (i32.const 0))
  (global $runs_cap (mut i32) (i32.const 0))
  (func $runs_push (param $kind i32) (param $count i32)
    (local $old i32) (local $ncap i32) (local $nptr i32)
    (if (i32.ge_u (global.get $runs_len) (global.get $runs_cap))
      (then
        ;; grow: allocate new buffer double, copy old content
        (local.set $old (global.get $runs))
        (local.set $ncap (i32.mul (i32.add (global.get $runs_cap) (i32.const 16)) (i32.const 2)))
        (local.set $nptr (call $alloc (i32.mul (local.get $ncap) (i32.const 8))))
        (memory.copy (local.get $nptr) (local.get $old) (i32.mul (global.get $runs_len) (i32.const 8)))
        (global.set $runs (local.get $nptr))
        (global.set $runs_cap (local.get $ncap))))
    (i32.store (i32.add (global.get $runs) (i32.mul (global.get $runs_len) (i32.const 8))) (local.get $kind))
    (i32.store (i32.add (global.get $runs) (i32.add (i32.mul (global.get $runs_len) (i32.const 8)) (i32.const 4))) (local.get $count))
    (global.set $runs_len (i32.add (global.get $runs_len) (i32.const 1))))

  ;; myers(a, n, b, m): fills $runs (reversed). Returns D.
  (func $myers (export "myers") (param $a i32) (param $n i32) (param $b i32) (param $m i32) (result i32)
    (local $d i32) (local $j i32) (local $k i32) (local $x i32) (local $y i32)
    (local $del i32) (local $ins i32) (local $canDel i32) (local $canIns i32)
    (local $prow i32) (local $row i32) (local $D i32) (local $kEnd i32)
    (local $xStart i32) (local $isDel i32) (local $keep i32)
    (global.set $runs_len (i32.const 0))
    (global.set $runs_cap (i32.const 0))
    (global.set $runs (call $alloc (i32.const 128))) ;; will grow via runs_push realloc (see note)
    (global.set $runs_cap (i32.const 16))
    ;; d = 0
    (call $v_ensure (i32.const 0))
    (local.set $x (i32.const 0))
    (block $s0
      (loop $l0
        (br_if $s0 (i32.or (i32.ge_u (local.get $x) (local.get $n)) (i32.ge_u (local.get $x) (local.get $m))))
        (br_if $s0 (i32.ne (i32.load (i32.add (local.get $a) (i32.mul (local.get $x) (i32.const 4))))
                            (i32.load (i32.add (local.get $b) (i32.mul (local.get $x) (i32.const 4))))))
        (local.set $x (i32.add (local.get $x) (i32.const 1)))
        (br $l0)))
    (i32.store (call $vrow (i32.const 0)) (local.get $x))
    (local.set $D (i32.const -1))
    (if (i32.and (i32.eq (local.get $x) (local.get $n)) (i32.eq (local.get $x) (local.get $m)))
      (then (local.set $D (i32.const 0)) (local.set $kEnd (i32.const 0))))
    (local.set $d (i32.const 1))
    (block $outer
      (loop $dl
        (br_if $outer (i32.ge_s (local.get $D) (i32.const 0)))
        (call $v_ensure (local.get $d))
        (local.set $row (call $vrow (local.get $d)))
        (local.set $prow (call $vrow (i32.sub (local.get $d) (i32.const 1))))
        (local.set $j (i32.const 0))
        (block $inner
          (loop $jl
            (br_if $inner (i32.gt_u (local.get $j) (local.get $d)))
            (local.set $k (i32.sub (i32.mul (local.get $j) (i32.const 2)) (local.get $d)))
            ;; del = j>0 ? Vprev[j-1] : -1 ; ins = j<d ? Vprev[j] : -1
            (local.set $del (if (result i32) (i32.gt_u (local.get $j) (i32.const 0))
              (then (i32.load (i32.add (local.get $prow) (i32.mul (i32.sub (local.get $j) (i32.const 1)) (i32.const 4)))))
              (else (i32.const -1))))
            (local.set $ins (if (result i32) (i32.lt_u (local.get $j) (local.get $d))
              (then (i32.load (i32.add (local.get $prow) (i32.mul (local.get $j) (i32.const 4)))))
              (else (i32.const -1))))
            (local.set $canDel (i32.and (i32.ge_s (local.get $del) (i32.const 0))
                                         (i32.lt_u (local.get $del) (local.get $n))))
            (local.set $canIns (i32.and (i32.ge_s (local.get $ins) (i32.const 0))
                                         (i32.lt_s (i32.sub (i32.sub (local.get $ins) (i32.const 1)) (local.get $k)) (local.get $m))))
            (if (i32.or (local.get $canDel) (local.get $canIns))
              (then
                (if (i32.and (local.get $canDel)
                             (i32.or (i32.eqz (local.get $canIns))
                                     (i32.ge_s (i32.add (local.get $del) (i32.const 1)) (local.get $ins))))
                  (then (local.set $x (i32.add (local.get $del) (i32.const 1))))
                  (else (local.set $x (local.get $ins))))
                (local.set $y (i32.sub (local.get $x) (local.get $k)))
                (block $snake
                  (loop $sl
                    (br_if $snake (i32.or (i32.ge_u (local.get $x) (local.get $n)) (i32.ge_u (local.get $y) (local.get $m))))
                    (br_if $snake (i32.ne (i32.load (i32.add (local.get $a) (i32.mul (local.get $x) (i32.const 4))))
                                          (i32.load (i32.add (local.get $b) (i32.mul (local.get $y) (i32.const 4))))))
                    (local.set $x (i32.add (local.get $x) (i32.const 1)))
                    (local.set $y (i32.add (local.get $y) (i32.const 1)))
                    (br $sl)))
                (i32.store (i32.add (local.get $row) (i32.mul (local.get $j) (i32.const 4))) (local.get $x))
                (if (i32.and (i32.eq (local.get $x) (local.get $n)) (i32.eq (local.get $y) (local.get $m)))
                  (then (local.set $D (local.get $d)) (local.set $kEnd (local.get $k)) (br $outer))))
              (else
                (i32.store (i32.add (local.get $row) (i32.mul (local.get $j) (i32.const 4))) (i32.const -1))))
            (local.set $j (i32.add (local.get $j) (i32.const 1)))
            (br $jl)))
        (local.set $d (i32.add (local.get $d) (i32.const 1)))
        (br $dl)))
    ;; ---- backtrack (emits runs reversed) ----
    (local.set $x (local.get $n))
    (local.set $y (local.get $m))
    (local.set $k (local.get $kEnd))
    (local.set $d (local.get $D))
    (block $bt
      (loop $bl
        (br_if $bt (i32.lt_s (local.get $d) (i32.const 1)))
        (local.set $prow (call $vrow (i32.sub (local.get $d) (i32.const 1))))
        (local.set $j (i32.div_s (i32.add (local.get $k) (local.get $d)) (i32.const 2)))
        (local.set $del (if (result i32) (i32.gt_u (local.get $j) (i32.const 0))
          (then (i32.load (i32.add (local.get $prow) (i32.mul (i32.sub (local.get $j) (i32.const 1)) (i32.const 4)))))
          (else (i32.const -1))))
        (local.set $ins (if (result i32) (i32.lt_u (local.get $j) (local.get $d))
          (then (i32.load (i32.add (local.get $prow) (i32.mul (local.get $j) (i32.const 4)))))
          (else (i32.const -1))))
        (local.set $canDel (i32.and (i32.ge_s (local.get $del) (i32.const 0))
                                     (i32.lt_u (local.get $del) (local.get $n))))
        (local.set $canIns (i32.and (i32.ge_s (local.get $ins) (i32.const 0))
                                     (i32.lt_s (i32.sub (i32.sub (local.get $ins) (i32.const 1)) (local.get $k)) (local.get $m))))
        (if (i32.and (local.get $canDel)
                     (i32.or (i32.eqz (local.get $canIns))
                             (i32.ge_s (i32.add (local.get $del) (i32.const 1)) (local.get $ins))))
          (then (local.set $xStart (i32.add (local.get $del) (i32.const 1))) (local.set $isDel (i32.const 1)))
          (else (local.set $xStart (local.get $ins)) (local.set $isDel (i32.const 0))))
        (local.set $keep (i32.sub (local.get $x) (local.get $xStart)))
        (if (i32.gt_s (local.get $keep) (i32.const 0))
          (then (call $runs_push (i32.const 0) (local.get $keep))))
        (if (local.get $isDel)
          (then
            (call $runs_push (i32.const 1) (i32.const 1))
            (local.set $x (i32.sub (local.get $xStart) (i32.const 1)))
            (local.set $y (i32.sub (local.get $x) (local.get $k)))
            (local.set $k (i32.sub (local.get $k) (i32.const 1))))
          (else
            (call $runs_push (i32.const 2) (i32.const 1))
            (local.set $x (local.get $xStart))
            (local.set $y (i32.sub (local.get $x) (local.get $k)))
            (local.set $k (i32.add (local.get $k) (i32.const 1)))))
        (local.set $d (i32.sub (local.get $d) (i32.const 1)))
        (br $bl)))
    (if (i32.gt_s (local.get $x) (i32.const 0))
      (then (call $runs_push (i32.const 0) (local.get $x))))
    (local.get $D))

  ;; reverse $runs in place (pairs of i32)
  (func $runs_reverse
    (local $i i32) (local $j i32) (local $a i32) (local $b i32)
    (local.set $i (i32.const 0))
    (local.set $j (i32.sub (global.get $runs_len) (i32.const 1)))
    (block $done
      (loop $lp
        (br_if $done (i32.ge_s (local.get $i) (local.get $j)))
        (local.set $a (i32.load (i32.add (global.get $runs) (i32.mul (local.get $i) (i32.const 8)))))
        (local.set $b (i32.load (i32.add (global.get $runs) (i32.add (i32.mul (local.get $i) (i32.const 8)) (i32.const 4)))))
        (i32.store (i32.add (global.get $runs) (i32.mul (local.get $i) (i32.const 8)))
          (i32.load (i32.add (global.get $runs) (i32.mul (local.get $j) (i32.const 8)))))
        (i32.store (i32.add (global.get $runs) (i32.add (i32.mul (local.get $i) (i32.const 8)) (i32.const 4)))
          (i32.load (i32.add (global.get $runs) (i32.add (i32.mul (local.get $j) (i32.const 8)) (i32.const 4)))))
        (i32.store (i32.add (global.get $runs) (i32.mul (local.get $j) (i32.const 8))) (local.get $a))
        (i32.store (i32.add (global.get $runs) (i32.add (i32.mul (local.get $j) (i32.const 8)) (i32.const 4))) (local.get $b))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (local.set $j (i32.sub (local.get $j) (i32.const 1)))
        (br $lp))))

  ;; ---- formatting ----
  ;; line span for (arr, idx): writes (bufPtr, start, end) via out params in memory $tmp3
  ;; Instead: $line_ptr(arr, idx) -> ptr to line bytes; $line_len(arr, idx) -> len; $line_bare(arr, idx) -> 0/1
  (func $line_ptr (param $arr i32) (param $idx i32) (result i32)
    (local $id i32) (local $buf i32)
    (local.set $id (i32.load (i32.add (local.get $arr) (i32.mul (local.get $idx) (i32.const 4)))))
    (local.set $buf (i32.load (i32.add (global.get $id_buf) (i32.mul (local.get $id) (i32.const 4)))))
    (i32.add
      (if (result i32) (i32.eqz (local.get $buf)) (then (global.get $old_ptr)) (else (global.get $new_ptr)))
      (i32.load (i32.add (global.get $id_start) (i32.mul (local.get $id) (i32.const 4))))))
  (func $line_len (param $arr i32) (param $idx i32) (result i32)
    (local $id i32)
    (local.set $id (i32.load (i32.add (local.get $arr) (i32.mul (local.get $idx) (i32.const 4)))))
    (i32.sub (i32.load (i32.add (global.get $id_end) (i32.mul (local.get $id) (i32.const 4))))
             (i32.load (i32.add (global.get $id_start) (i32.mul (local.get $id) (i32.const 4))))))
  ;; write one patch line: op byte + line bytes (+ "\n%\n" if bare). Returns new dst.
  (func $write_line (param $dst i32) (param $op i32) (param $arr i32) (param $idx i32) (result i32)
    (local $ptr i32) (local $len i32) (local $bare i32)
    (local.set $ptr (call $line_ptr (local.get $arr) (local.get $idx)))
    (local.set $len (call $line_len (local.get $arr) (local.get $idx)))
    ;; bare if last byte is not '\n'
    (local.set $bare (i32.eqz (i32.eq (i32.load8_u (i32.add (local.get $ptr) (i32.sub (local.get $len) (i32.const 1))))
                                       (i32.const 10))))
    (i32.store8 (local.get $dst) (local.get $op))
    (local.set $dst (i32.add (local.get $dst) (i32.const 1)))
    (memory.copy (local.get $dst) (local.get $ptr) (local.get $len))
    (local.set $dst (i32.add (local.get $dst) (local.get $len)))
    (if (local.get $bare)
      (then
        (i32.store8 (local.get $dst) (i32.const 10))
        (i32.store8 (i32.add (local.get $dst) (i32.const 1)) (i32.const 37))
        (i32.store8 (i32.add (local.get $dst) (i32.const 2)) (i32.const 10))
        (local.set $dst (i32.add (local.get $dst) (i32.const 3)))))
    (local.get $dst))

  ;; format(runs, runsLen, A, n, B, m) -> outLen; output at $out_ptr
  (func $format (param $runsPtr i32) (param $runsLen i32) (param $A i32) (param $n i32) (param $B i32) (param $m i32) (param $oldLen i32) (param $newLen i32) (result i32)
    (local $dst i32) (local $deleted i32) (local $inserted i32)
    (local $o i32) (local $p i32) (local $ri i32) (local $kind i32) (local $count i32)
    ;; changes buffer: (o,p,dels,ins) * 4 i32; allocate generously (runsLen entries)
    (local $ch i32) (local $chLen i32) (local $ci i32)
    ;; hunks: list of (startIdx, endIdx) into changes
    (local $hu i32) (local $huLen i32) (local $hi i32)
    (local $c i32) (local $first i32) (local $last i32)
    (local $oldStart i32) (local $newStart i32) (local $after i32) (local $oldEnd i32) (local $newEnd i32)
    (local $at i32) (local $t i32) (local $co i32) (local $cp i32) (local $cd i32) (local $cn i32)
    (local.set $ch (call $alloc (i32.mul (i32.add (local.get $runsLen) (i32.const 1)) (i32.const 16))))
    (local.set $chLen (i32.const 0))
    (local.set $o (i32.const 0)) (local.set $p (i32.const 0))
    (local.set $deleted (i32.const 0)) (local.set $inserted (i32.const 0))
    (local.set $ri (i32.const 0))
    (block $rdone
      (loop $rl
        (br_if $rdone (i32.ge_u (local.get $ri) (local.get $runsLen)))
        (local.set $kind (i32.load (i32.add (local.get $runsPtr) (i32.mul (local.get $ri) (i32.const 8)))))
        (local.set $count (i32.load (i32.add (local.get $runsPtr) (i32.add (i32.mul (local.get $ri) (i32.const 8)) (i32.const 4)))))
        (if (i32.eq (local.get $kind) (i32.const 0))
          (then
            (local.set $o (i32.add (local.get $o) (local.get $count)))
            (local.set $p (i32.add (local.get $p) (local.get $count))))
          (else
            ;; find or create change: need a new one if none yet, or if the
            ;; last change does not continue at (o,p)
            (local.set $t (i32.const 0))
            (if (i32.eqz (local.get $chLen))
              (then (local.set $t (i32.const 1)))
              (else
                (local.set $c (i32.add (local.get $ch) (i32.mul (i32.sub (local.get $chLen) (i32.const 1)) (i32.const 16))))
                (if (i32.or
                      (i32.ne (i32.add (i32.load (local.get $c)) (i32.load (i32.add (local.get $c) (i32.const 8)))) (local.get $o))
                      (i32.ne (i32.add (i32.load (i32.add (local.get $c) (i32.const 4))) (i32.load (i32.add (local.get $c) (i32.const 12)))) (local.get $p)))
                  (then (local.set $t (i32.const 1))))))
            (if (local.get $t)
              (then
                (local.set $c (i32.add (local.get $ch) (i32.mul (local.get $chLen) (i32.const 16))))
                (i32.store (local.get $c) (local.get $o))
                (i32.store (i32.add (local.get $c) (i32.const 4)) (local.get $p))
                (i32.store (i32.add (local.get $c) (i32.const 8)) (i32.const 0))
                (i32.store (i32.add (local.get $c) (i32.const 12)) (i32.const 0))
                (local.set $chLen (i32.add (local.get $chLen) (i32.const 1)))))
            (local.set $c (i32.add (local.get $ch) (i32.mul (i32.sub (local.get $chLen) (i32.const 1)) (i32.const 16))))
            (if (i32.eq (local.get $kind) (i32.const 1))
              (then
                (i32.store (i32.add (local.get $c) (i32.const 8))
                  (i32.add (i32.load (i32.add (local.get $c) (i32.const 8))) (local.get $count)))
                (local.set $o (i32.add (local.get $o) (local.get $count)))
                (local.set $deleted (i32.add (local.get $deleted) (local.get $count))))
              (else
                (i32.store (i32.add (local.get $c) (i32.const 12))
                  (i32.add (i32.load (i32.add (local.get $c) (i32.const 12))) (local.get $count)))
                (local.set $p (i32.add (local.get $p) (local.get $count)))
                (local.set $inserted (i32.add (local.get $inserted) (local.get $count)))))))
        (local.set $ri (i32.add (local.get $ri) (i32.const 1)))
        (br $rl)))
    ;; hunks: (start,end) change indices; gap <= 6 kept lines merges
    (local.set $hu (call $alloc (i32.mul (i32.add (local.get $chLen) (i32.const 1)) (i32.const 8))))
    (local.set $huLen (i32.const 0))
    (local.set $ci (i32.const 0))
    (block $hdone
      (loop $hl
        (br_if $hdone (i32.ge_u (local.get $ci) (local.get $chLen)))
        (if (i32.gt_u (local.get $huLen) (i32.const 0))
          (then
            ;; prev hunk's last change
            (local.set $last (i32.load (i32.add (local.get $hu)
              (i32.add (i32.mul (i32.sub (local.get $huLen) (i32.const 1)) (i32.const 8)) (i32.const 4)))))
            (local.set $c (i32.add (local.get $ch) (i32.mul (local.get $last) (i32.const 16))))
            (local.set $t (i32.sub
              (i32.load (i32.add (local.get $ch) (i32.mul (local.get $ci) (i32.const 16))))
              (i32.add (i32.load (local.get $c))
                       (i32.load (i32.add (local.get $c) (i32.const 8))))))
            (if (i32.le_u (local.get $t) (i32.const 6))
              (then
                ;; extend hunk: update its end
                (i32.store (i32.add (local.get $hu)
                  (i32.add (i32.mul (i32.sub (local.get $huLen) (i32.const 1)) (i32.const 8)) (i32.const 4)))
                  (local.get $ci))
                (local.set $ci (i32.add (local.get $ci) (i32.const 1)))
                (br $hl)))))
        ;; new hunk [ci, ci]
        (i32.store (i32.add (local.get $hu) (i32.mul (local.get $huLen) (i32.const 8))) (local.get $ci))
        (i32.store (i32.add (local.get $hu) (i32.add (i32.mul (local.get $huLen) (i32.const 8)) (i32.const 4))) (local.get $ci))
        (local.set $huLen (i32.add (local.get $huLen) (i32.const 1)))
        (local.set $ci (i32.add (local.get $ci) (i32.const 1)))
        (br $hl)))
    ;; output buffer: every input byte appears at most once in the patch,
    ;; plus per-line op bytes and headers — size from byte lengths, not line count
    (global.set $out_ptr (call $alloc (i32.add (i32.add (i32.add (local.get $oldLen) (local.get $newLen)) (i32.mul (i32.add (local.get $n) (local.get $m)) (i32.const 16))) (i32.const 4096))))
    (local.set $dst (global.get $out_ptr))
    ;; header: "makefun-diff/1 old=N new=M hunks=H deleted=D inserted=I\n"
    (memory.copy (local.get $dst) (i32.const 0) (i32.const 0)) ;; placeholder no-op (keeps structure)
    (local.set $dst (call $write_str (local.get $dst) (i32.const 1000) (i32.const 15))) ;; "makefun-diff/1 "
    (local.set $dst (call $write_str (local.get $dst) (i32.const 1016) (i32.const 4)))  ;; "old="
    (local.set $dst (call $write_u32 (local.get $dst) (local.get $n)))
    (local.set $dst (call $write_str (local.get $dst) (i32.const 1020) (i32.const 5)))  ;; " new="
    (local.set $dst (call $write_u32 (local.get $dst) (local.get $m)))
    (local.set $dst (call $write_str (local.get $dst) (i32.const 1025) (i32.const 7)))  ;; " hunks="
    (local.set $dst (call $write_u32 (local.get $dst) (local.get $huLen)))
    (local.set $dst (call $write_str (local.get $dst) (i32.const 1032) (i32.const 9)))  ;; " deleted="
    (local.set $dst (call $write_u32 (local.get $dst) (local.get $deleted)))
    (local.set $dst (call $write_str (local.get $dst) (i32.const 1041) (i32.const 10))) ;; " inserted="
    (local.set $dst (call $write_u32 (local.get $dst) (local.get $inserted)))
    (i32.store8 (local.get $dst) (i32.const 10))
    (local.set $dst (i32.add (local.get $dst) (i32.const 1)))
    ;; hunks
    (local.set $hi (i32.const 0))
    (block $hwdone
      (loop $hwl
        (br_if $hwdone (i32.ge_u (local.get $hi) (local.get $huLen)))
        (local.set $first (i32.load (i32.add (local.get $hu) (i32.mul (local.get $hi) (i32.const 8)))))
        (local.set $last (i32.load (i32.add (local.get $hu) (i32.add (i32.mul (local.get $hi) (i32.const 8)) (i32.const 4)))))
        (local.set $c (i32.add (local.get $ch) (i32.mul (local.get $first) (i32.const 16))))
        (local.set $co (i32.load (local.get $c)))
        (local.set $cp (i32.load (i32.add (local.get $c) (i32.const 4))))
        (local.set $oldStart (if (result i32) (i32.ge_s (i32.sub (local.get $co) (i32.const 3)) (i32.const 0))
          (then (i32.sub (local.get $co) (i32.const 3))) (else (i32.const 0))))
        (local.set $newStart (i32.sub (local.get $cp) (i32.sub (local.get $co) (local.get $oldStart))))
        (local.set $c (i32.add (local.get $ch) (i32.mul (local.get $last) (i32.const 16))))
        (local.set $after (local.get $n))
        (local.set $after (i32.sub (local.get $after) (i32.add (i32.load (local.get $c)) (i32.load (i32.add (local.get $c) (i32.const 8))))))
        (if (i32.gt_u (local.get $after) (i32.const 3)) (then (local.set $after (i32.const 3))))
        (local.set $oldEnd (i32.add (i32.add (i32.load (local.get $c)) (i32.load (i32.add (local.get $c) (i32.const 8)))) (local.get $after)))
        (local.set $newEnd (i32.add (i32.add (i32.load (i32.add (local.get $c) (i32.const 4))) (i32.load (i32.add (local.get $c) (i32.const 12)))) (local.get $after)))
        ;; "@ os ol ns nl\n"
        (i32.store8 (local.get $dst) (i32.const 64))
        (local.set $dst (i32.add (local.get $dst) (i32.const 1)))
        (i32.store8 (local.get $dst) (i32.const 32))
        (local.set $dst (i32.add (local.get $dst) (i32.const 1)))
        (local.set $dst (call $write_u32 (local.get $dst) (i32.add (local.get $oldStart) (i32.const 1))))
        (i32.store8 (local.get $dst) (i32.const 32))
        (local.set $dst (i32.add (local.get $dst) (i32.const 1)))
        (local.set $dst (call $write_u32 (local.get $dst) (i32.sub (local.get $oldEnd) (local.get $oldStart))))
        (i32.store8 (local.get $dst) (i32.const 32))
        (local.set $dst (i32.add (local.get $dst) (i32.const 1)))
        (local.set $dst (call $write_u32 (local.get $dst) (i32.add (local.get $newStart) (i32.const 1))))
        (i32.store8 (local.get $dst) (i32.const 32))
        (local.set $dst (i32.add (local.get $dst) (i32.const 1)))
        (local.set $dst (call $write_u32 (local.get $dst) (i32.sub (local.get $newEnd) (local.get $newStart))))
        (i32.store8 (local.get $dst) (i32.const 10))
        (local.set $dst (i32.add (local.get $dst) (i32.const 1)))
        ;; lines
        (local.set $at (local.get $oldStart))
        (local.set $ci (local.get $first))
        (block $cldone
          (loop $cl
            (br_if $cldone (i32.gt_u (local.get $ci) (local.get $last)))
            (local.set $c (i32.add (local.get $ch) (i32.mul (local.get $ci) (i32.const 16))))
            (local.set $co (i32.load (local.get $c)))
            (local.set $cp (i32.load (i32.add (local.get $c) (i32.const 4))))
            (local.set $cd (i32.load (i32.add (local.get $c) (i32.const 8))))
            (local.set $cn (i32.load (i32.add (local.get $c) (i32.const 12))))
            (block $kdone
              (loop $kl
                (br_if $kdone (i32.ge_u (local.get $at) (local.get $co)))
                (local.set $dst (call $write_line (local.get $dst) (i32.const 61) (local.get $A) (local.get $at)))
                (local.set $at (i32.add (local.get $at) (i32.const 1)))
                (br $kl)))
            (local.set $t (i32.const 0))
            (block $ddone
              (loop $dl2
                (br_if $ddone (i32.ge_u (local.get $t) (local.get $cd)))
                (local.set $dst (call $write_line (local.get $dst) (i32.const 45) (local.get $A) (i32.add (local.get $co) (local.get $t))))
                (local.set $t (i32.add (local.get $t) (i32.const 1)))
                (br $dl2)))
            (local.set $t (i32.const 0))
            (block $idone
              (loop $il
                (br_if $idone (i32.ge_u (local.get $t) (local.get $cn)))
                (local.set $dst (call $write_line (local.get $dst) (i32.const 43) (local.get $B) (i32.add (local.get $cp) (local.get $t))))
                (local.set $t (i32.add (local.get $t) (i32.const 1)))
                (br $il)))
            (local.set $at (i32.add (local.get $co) (local.get $cd)))
            (local.set $ci (i32.add (local.get $ci) (i32.const 1)))
            (br $cl)))
        (block $tdone
          (loop $tl
            (br_if $tdone (i32.ge_u (local.get $at) (local.get $oldEnd)))
            (local.set $dst (call $write_line (local.get $dst) (i32.const 61) (local.get $A) (local.get $at)))
            (local.set $at (i32.add (local.get $at) (i32.const 1)))
            (br $tl)))
        (local.set $hi (i32.add (local.get $hi) (i32.const 1)))
        (br $hwl)))
    (i32.sub (local.get $dst) (global.get $out_ptr)))

  ;; copy $len bytes from static data at $src to $dst
  (func $write_str (param $dst i32) (param $src i32) (param $len i32) (result i32)
    (memory.copy (local.get $dst) (local.get $src) (local.get $len))
    (i32.add (local.get $dst) (local.get $len)))

  ;; ---- solve: full pipeline for one case ----
  (func (export "solve") (param $oldPtr i32) (param $oldLen i32) (param $newPtr i32) (param $newLen i32) (param $heapStart i32) (result i32)
    (local $spansO i32) (local $spansN i32) (local $nO i32) (local $nN i32)
    (local $idsO i32) (local $idsN i32) (local $tsize i32)
    (local $pre i32) (local $suf i32) (local $n i32) (local $m i32)
    (local $a i32) (local $b i32) (local $D i32) (local $i i32)
    (global.set $old_ptr (local.get $oldPtr))
    (global.set $new_ptr (local.get $newPtr))
    (global.set $heap (local.get $heapStart))
    (global.set $vptr (i32.const 0))
    (global.set $vcap (i32.const 0))
    (global.set $next_id (i32.const 0))
    ;; tokenize
    (local.set $spansO (call $alloc (i32.mul (i32.add (local.get $oldLen) (i32.const 2)) (i32.const 8))))
    (local.set $spansN (call $alloc (i32.mul (i32.add (local.get $newLen) (i32.const 2)) (i32.const 8))))
    (local.set $nO (call $tokenize (local.get $oldPtr) (local.get $oldLen) (local.get $spansO)))
    (local.set $nN (call $tokenize (local.get $newPtr) (local.get $newLen) (local.get $spansN)))
    ;; hash table: size = pow2 >= 2*(nO+nN+16)
    (local.set $tsize (i32.const 1024))
    (block $tbig
      (loop $tl
        (br_if $tbig (i32.ge_u (local.get $tsize) (i32.mul (i32.add (i32.add (local.get $nO) (local.get $nN)) (i32.const 16)) (i32.const 2))))
        (local.set $tsize (i32.mul (local.get $tsize) (i32.const 2)))
        (br $tl)))
    (global.set $table (call $alloc (i32.mul (local.get $tsize) (i32.const 16))))
    (global.set $tmask (i32.sub (local.get $tsize) (i32.const 1)))
    (memory.fill (global.get $table) (i32.const 0) (i32.mul (local.get $tsize) (i32.const 16)))
    (global.set $id_buf (call $alloc (i32.mul (i32.add (i32.add (local.get $nO) (local.get $nN)) (i32.const 1)) (i32.const 4))))
    (global.set $id_start (call $alloc (i32.mul (i32.add (i32.add (local.get $nO) (local.get $nN)) (i32.const 1)) (i32.const 4))))
    (global.set $id_end (call $alloc (i32.mul (i32.add (i32.add (local.get $nO) (local.get $nN)) (i32.const 1)) (i32.const 4))))
    (local.set $idsO (call $alloc (i32.mul (i32.add (local.get $nO) (i32.const 1)) (i32.const 4))))
    (local.set $idsN (call $alloc (i32.mul (i32.add (local.get $nN) (i32.const 1)) (i32.const 4))))
    (call $intern (local.get $oldPtr) (i32.const 0) (local.get $spansO) (local.get $nO) (local.get $idsO))
    (call $intern (local.get $newPtr) (i32.const 1) (local.get $spansN) (local.get $nN) (local.get $idsN))
    ;; prefix / suffix trim
    (local.set $pre (i32.const 0))
    (block $pdone
      (loop $pl
        (br_if $pdone (i32.or (i32.ge_u (local.get $pre) (local.get $nO)) (i32.ge_u (local.get $pre) (local.get $nN))))
        (br_if $pdone (i32.ne (i32.load (i32.add (local.get $idsO) (i32.mul (local.get $pre) (i32.const 4))))
                               (i32.load (i32.add (local.get $idsN) (i32.mul (local.get $pre) (i32.const 4))))))
        (local.set $pre (i32.add (local.get $pre) (i32.const 1)))
        (br $pl)))
    (local.set $suf (i32.const 0))
    (block $sdone
      (loop $sl2
        (br_if $sdone (i32.or (i32.ge_u (local.get $suf) (i32.sub (local.get $nO) (local.get $pre)))
                              (i32.ge_u (local.get $suf) (i32.sub (local.get $nN) (local.get $pre)))))
        (br_if $sdone (i32.ne
          (i32.load (i32.add (local.get $idsO) (i32.mul (i32.sub (i32.sub (local.get $nO) (i32.const 1)) (local.get $suf)) (i32.const 4))))
          (i32.load (i32.add (local.get $idsN) (i32.mul (i32.sub (i32.sub (local.get $nN) (i32.const 1)) (local.get $suf)) (i32.const 4))))))
        (local.set $suf (i32.add (local.get $suf) (i32.const 1)))
        (br $sl2)))
    (local.set $n (i32.sub (i32.sub (local.get $nO) (local.get $pre)) (local.get $suf)))
    (local.set $m (i32.sub (i32.sub (local.get $nN) (local.get $pre)) (local.get $suf)))
    (local.set $a (i32.add (local.get $idsO) (i32.mul (local.get $pre) (i32.const 4))))
    (local.set $b (i32.add (local.get $idsN) (i32.mul (local.get $pre) (i32.const 4))))
    ;; myers on the middle (unless empty)
    (if (i32.or (i32.gt_u (local.get $n) (i32.const 0)) (i32.gt_u (local.get $m) (i32.const 0)))
      (then (local.set $D (call $myers (local.get $a) (local.get $n) (local.get $b) (local.get $m))))
      (else (global.set $runs_len (i32.const 0))))
    (call $runs_reverse)
    ;; build final runs: [KEEP pre] + middle runs + [KEEP suf], merging adjacent keeps.
    ;; Reuse a fresh runs buffer: shift middle runs right by one slot if needed is messy;
    ;; instead format() takes runs + pre/suf separately: prepend/append in a new buffer.
    (local.set $i (call $alloc (i32.mul (i32.add (global.get $runs_len) (i32.const 2)) (i32.const 8))))
    ;; copy middle runs to $i (will merge below)
    (memory.copy (local.get $i) (global.get $runs) (i32.mul (global.get $runs_len) (i32.const 8)))
    ;; We format from a runs list built here: emit pre-keep, middle runs, suf-keep into $i2
    ;; Simplest: build the final list in place at $i with a write cursor.
    ;; (middle runs are already at $i; prepend by moving them 1 slot if pre>0.)
    (if (i32.gt_u (local.get $pre) (i32.const 0))
      (then
        (memory.copy (i32.add (local.get $i) (i32.const 8)) (local.get $i)
                     (i32.mul (global.get $runs_len) (i32.const 8)))
        (i32.store (local.get $i) (i32.const 0))
        (i32.store (i32.add (local.get $i) (i32.const 4)) (local.get $pre))
        (global.set $runs_len (i32.add (global.get $runs_len) (i32.const 1)))))
    ;; merge first two if both keep (middle runs may start with keep only when pre==0... actually
    ;; middle runs start with keep only if the middle's own prefix trim left keeps, impossible:
    ;; myers trims the middle's prefix, so its first run is never keep unless D==0 (identical middle,
    ;; impossible since pre/suf already trimmed). So no merge needed at the front.)
    (if (i32.gt_u (local.get $suf) (i32.const 0))
      (then
        ;; append suf keep, merging with last run if keep
        (if (i32.and (i32.gt_u (global.get $runs_len) (i32.const 0))
                     (i32.eqz (i32.load (i32.add (local.get $i)
                       (i32.mul (i32.sub (global.get $runs_len) (i32.const 1)) (i32.const 8))))))
          (then
            (i32.store (i32.add (local.get $i)
              (i32.add (i32.mul (i32.sub (global.get $runs_len) (i32.const 1)) (i32.const 8)) (i32.const 4)))
              (i32.add (i32.load (i32.add (local.get $i)
                (i32.add (i32.mul (i32.sub (global.get $runs_len) (i32.const 1)) (i32.const 8)) (i32.const 4))))
                (local.get $suf))))
          (else
            (i32.store (i32.add (local.get $i) (i32.mul (global.get $runs_len) (i32.const 8))) (i32.const 0))
            (i32.store (i32.add (local.get $i) (i32.add (i32.mul (global.get $runs_len) (i32.const 8)) (i32.const 4))) (local.get $suf))
            (global.set $runs_len (i32.add (global.get $runs_len) (i32.const 1)))))))
    (call $format (local.get $i) (global.get $runs_len) (local.get $idsO) (local.get $nO) (local.get $idsN) (local.get $nN) (local.get $oldLen) (local.get $newLen)))

  ;; static strings for the header, placed at fixed offsets (>= 1000, below heap start 1024? no:
  ;; heap starts at 1024 and alloc() aligns; data segments live below 1024 safely.)
  (data (i32.const 1000) "makefun-diff/1 ")
  (data (i32.const 1016) "old=")
  (data (i32.const 1020) " new=")
  (data (i32.const 1025) " hunks=")
  (data (i32.const 1032) " deleted=")
  (data (i32.const 1041) " inserted=")
)

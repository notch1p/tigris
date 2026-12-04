;; == System F IR ==

let println : ∀a, a → Unit = Λ a. %println

let y : Unit = println@Int 40 and x : Unit = let _ : Unit = y in println@Int 30

let x' : Unit =
  match println@Int 30 with
  | x =>
    if match x with
    | () => true
    then
      ()
    else
      match println@Int 30 with
      
;; == TCNF IR ==

let println#2/1 (η#3 : a) : Unit = let ffi#4 : Unit = @%println(#3) in ret #4

let y#5/0 : Unit = let app#6 : Unit = #2(40) in ret #6

let x#7/0 : Unit = let app#8 : Unit = #2(30) in ret #8

let x'#9/0 : Unit =
  let app#10 : Unit = #2(30)
  join κ#11 (v#12 : Bool) : Bool =
    case #12 of
      true => ret ();
      false =>
        let app#13 : Unit = #2(30)
        join fail#14 : Unit = let fail#15 : Unit = #0(#13) in ret #15
        in
          jump #14()
  case #10 of () => jump #11(true); _ => (⊥ : Bool)

let main#16/0 : Unit = ret ()
;; == TCNF CC & Optimize'd ==

let println#2/1 (η#3 : a) : Unit = let ffi#4 : Unit = @%println(#3) in ret #4

let y#5/0 : Unit = let app#6 : Unit = #2(40) in ret #6

let x#7/0 : Unit = let app#8 : Unit = #2(30) in ret #8

let x'#9/0 : Unit =
  let app#10 : Unit = #2(30)
  join κ#11 (v#12 : Bool) : Bool =
    case #12 of
      true => ret ();
      false =>
        let app#13 : Unit = #2(30)
        join fail#14 : Unit = let fail#15 : Unit = #0(#13) in ret #15
        in
          jump #14()
  case #10 of () => jump #11(true); _ => (⊥ : Bool)

let main#16/0 : Unit = ret ()
;; == Runtime ==
(load "runtime.lisp")

;; == Linked Lisp Source ==
(load "ffi.lisp")

;; == Common Lisp ==

; Prelude
(declaim (optimize (speed 3) (safety 0) (debug 0)))
(load "runtime.lisp")
(defstruct (clos (:constructor %clos (fn arity)))
  (fn #'identity :type function)
  (arity 0 :type fixnum))
(defun %apply-slow (c args)
  (declare (type list args))
  (let ((n (length args)) (k (clos-arity c)))
    (cond
      ((= n k) (apply (clos-fn c) args))
      ((< n k) (%clos (lambda (&rest more)
                        (apply (clos-fn c)
                               (append args more)))
                      (- k n)))
      (t (%apply-slow (apply (clos-fn c)
                             (subseq args 0 k))
                      (nthcdr k args))))))


; ftype
(declaim (ftype (function (t) null) |println-2|))

(declaim (type null |y-5|))

(declaim (type null |x-7|))

(declaim (type null |x'-9|))

(declaim (type null |main-16|))

; body
(defun |println-2| (|η-3|)
  (%println |η-3|))

(defparameter |y-5|
  (|println-2| 40))

(defparameter |x-7|
  (|println-2| 30))

(defparameter |x'-9|
  (let* ((|app-10| (|println-2| 30)))
     (labels ((|κ-11| (|v-12|)
                (if |v-12|
                  nil
                  (let* ((|app-13| (|println-2| 30)))
                     (labels ((|fail-14| ()
                                (error 'match-failure :discr (list |app-13|))))
                        (|fail-14|))))))
        (|κ-11| t))))

(defparameter |main-16|
  nil)

;; == System F IR ==

let i_Monad_0 : ∀s, Monad (Λa. s → s × a) =
  Λ s.
    Monad@(Λa. s → s × a) Λ a₃. fun x : a₃ => fun st : s => ⟨st, x⟩
      Λ a₄ b₁.
        fun m : s → s × a₄ =>
          fun f : a₄ → s → s × b₁ =>
            fun st : s =>
              let ?p₀ : s × a₄ = m st
              and st2 : s =
                match ?p₀ with
                | (st2, x) => st2
              and x : a₄ =
                match ?p₀ with
                | (st2, x) => x
              in f x st2

let main : Int × Int =
  let rd_Monad_0 : Monad (Λa. Int → Int × a) = i_Monad_0@Int
  in rd_Monad_0[1, bind]@(Λa. Int → Int × a)
       (rd_Monad_0[0, pure]@(Λa. Int → Int × a) 1)
       fun x : Int => rd_Monad_0[0, pure]@(Λa. Int → Int × a) (add x 1)
       42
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


; struct
(defstruct (|Monad| (:conc-name |Monad/|) (:constructor nil) (:predicate nil))
  (|tag| 0 :type (unsigned-byte 8)))

(defstruct (|c/Monad| (:include |Monad| (|tag| 0))
  (:conc-name |Monad/|)
  (:constructor |mk/Monad| (|f0| |f1|))
  (:predicate |Monad?|))
  (|f0| nil)
  (|f1| nil))

; gapply
(defun gapply1 (c a1)
  (if (eql (clos-arity c) 1)
    (funcall (clos-fn c) a1)
    (%apply-slow c (list a1))))

(defun gapply2 (c a1 a2)
  (if (eql (clos-arity c) 2)
    (funcall (clos-fn c) a1 a2)
    (%apply-slow c (list a1 a2))))

; ftype
(declaim (ftype (function (t t) cons) |fn-32|))

(declaim (ftype (function (clos clos t) cons) |fn-33|))

(declaim (ftype (function (integer) clos) |fn-34|))

(declaim (type |Monad| |i_Monad_0-2|))

(declaim (type cons |main-22|))

; body
(defun |fn-32| (|x-4| |st-5|)
  (cons |st-5| |x-4|))

(defun |fn-33| (|m-8| |f-9| |st-10|)
  (let* ((|app-11| (gapply1 |m-8| |st-10|)))
     (labels ((|κ-12| (|v-13|)
                (labels ((|κ-14| (|v-15|) (gapply2 |f-9| |v-15| |v-13|)))
                   (let* ((|snd-18| (cdr |app-11|))) (|κ-14| |snd-18|)))))
        (let* ((|fst-19| (car |app-11|))) (|κ-12| |fst-19|)))))

(defun |fn-34| (|x-27|)
  (let* ((|π-29| (%int+ |x-27| 1)))
     (%clos (lambda (|g0|)
         (|fn-32| |π-29| |g0|))
       1)))

(defparameter |i_Monad_0-2|
  (let* ((|fn-3| (%clos (function |fn-32|) 2))
         (|fn-7| (%clos (function |fn-33|) 3)))
     (|mk/Monad| |fn-3| |fn-7|)))

(defparameter |main-22|
  (let* ((|app-25| (%clos (lambda (|g1|)
               (|fn-32| 1 |g1|))
             1))
         (|fn-26| (%clos (function |fn-34|) 1)))
     (|fn-33| |app-25| |fn-26| 42)))

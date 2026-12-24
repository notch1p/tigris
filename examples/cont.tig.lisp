;; == Linked Lisp Source ==
(load "ffi.lisp")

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


; gapply
(defun gapply1 (c a1)
  (if (eql (clos-arity c) 1)
    (funcall (clos-fn c) a1)
    (%apply-slow c (list a1))))

; ftype
(declaim (ftype (function (t clos) t) |fn-59|))

(declaim (ftype (function (clos clos t) t) |fn-61|))

(declaim (ftype (function (clos clos clos) t) |fn-60|))

(declaim (ftype (function (clos t clos) t) |fn-64|))

(declaim (ftype (function (clos t) t) |fn-63|))

(declaim (ftype (function (clos clos) t) |fn-62|))

(declaim (ftype (function (clos integer) t) |fn-66|))

(declaim (ftype (function (clos) t) |fn-65|))

(declaim (ftype (function (integer) integer) |fn-67|))

(declaim (ftype (function (t clos) t) |run-8|))

(declaim (ftype (function (t clos) t) |bind-15|))

(declaim (ftype (function (clos) t) |call/cc-30|))

(declaim (type integer |main-55|))

; body
(defun |fn-59| (|x-3| |k-5|)
  (gapply1 |k-5| |x-3|))

(defun |fn-61| (|f-17| |k-20| |a-22|)
  (labels ((|κ-23| (|v-24|) (gapply1 |v-24| |k-20|)))
     (let* ((|app-26| (gapply1 |f-17| |a-22|))) (|κ-23| |app-26|))))

(defun |fn-60| (|f-17| |f-18| |k-20|)
  (let* ((|fn-21| (%clos (lambda (|g0|)
               (|fn-61| |f-17| |k-20| |g0|))
             1)))
     (gapply1 |f-18| |fn-21|)))

(defun |fn-64| (|k-33| |a-38| |_-40|)
  (gapply1 |k-33| |a-38|))

(defun |fn-63| (|k-33| |a-38|)
  (%clos (lambda (|g1|)
      (|fn-64| |k-33| |a-38| |g1|))
    1))

(defun |fn-62| (|f-31| |k-33|)
  (labels ((|κ-34| (|v-35|) (gapply1 |v-35| |k-33|)))
     (let* ((|fn-37| (%clos (lambda (|g2|)
                  (|fn-63| |k-33| |g2|))
                1))
            (|app-43| (gapply1 |f-31| |fn-37|)))
        (|κ-34| |app-43|))))

(defun |fn-66| (|k-48| |_-51|)
  (gapply1 |k-48| 42))

(defun |fn-65| (|k-48|)
  (let* ((|app-49| (|return-2| 0))
         (|fn-50| (%clos (lambda (|g3|)
               (|fn-66| |k-48| |g3|))
             1)))
     (|bind-15| |app-49| |fn-50|)))

(defun |fn-67| (|x-57|)
  |x-57|)

(defun |return-2| (|x-3|)
  (%clos (lambda (|g4|)
      (|fn-59| |x-3| |g4|))
    1))

(defun |run-8| (|c-9| |k-10|)
  (labels ((|κ-11| (|v-12|) (gapply1 |v-12| |k-10|))) (|κ-11| |c-9|)))

(defun |bind-15| (|?x₀-16| |f-17|)
  (%clos (lambda (|g5|)
      (|fn-60| |f-17| |?x₀-16| |g5|))
    1))

(defun |call/cc-30| (|f-31|)
  (%clos (lambda (|g6|)
      (|fn-62| |f-31| |g6|))
    1))

(defparameter |f-46|
  (let* ((|fn-47| (%clos (function |fn-65|) 1))) (|call/cc-30| |fn-47|)))

(defparameter |main-55|
  (let* ((|fn-56| (%clos (function |fn-67|) 1))) (|run-8| |f-46| |fn-56|)))

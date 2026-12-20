;; == System F IR ==

let id : ∀α, α → α = Λ α. fun x : α => x

let consP : (∀a, a → a) → List (∀a, a → a) → List (∀a, a → a) = Cons@(∀a, a → a)

let p : (∀a, a → a) × Int = ⟨Λ a₁. fun x : a₁ => x, 1⟩

let both : (∀a, a → a) × Int → Int × Bool =
  fun q : (∀a, a → a) × Int =>
    match q with
    | (g, n) => ⟨g@Int n, g@Bool true⟩

let firstBoth : List (∀a, a → a) → Int × Bool =
  fun l : List (∀a, a → a) =>
    match l with
    | Cons g _ => ⟨g@Int 1, g@Bool true⟩
    | Nil => ⟨0, false⟩

let main : (Int × Bool) × Int × Bool =
  ⟨both p, firstBoth (consP Λ a₁. id@a₁ Nil@(∀a, a → a))⟩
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
(defstruct (|List| (:conc-name |List/|) (:constructor nil) (:predicate nil))
  (|tag| 0 :type (unsigned-byte 8)))

(defstruct (|c/Nil| (:include |List| (|tag| 0))
  (:conc-name |Nil/|)
  (:constructor |mk/Nil| ())
  (:predicate |Nil?|)))

(defstruct (|c/Cons| (:include |List| (|tag| 1))
  (:conc-name |Cons/|)
  (:constructor |mk/Cons| (|f0| |f1|))
  (:predicate |Cons?|))
  (|f0| nil)
  (|f1| nil))

; gapply
(defun gapply1 (c a1)
  (if (eql (clos-arity c) 1)
    (funcall (clos-fn c) a1)
    (%apply-slow c (list a1))))

; ftype
(declaim (ftype (function (clos |List|) |List|) |Cons-34|))

(declaim (type clos |consP-4|))

(declaim (type cons |p-9|))

(declaim (ftype (function (cons) cons) |both-13|))

(declaim (ftype (function (|List|) cons) |firstBoth-20|))

(declaim (type cons |main-28|))

; body
(defun |Cons-34| (|η-6| |η-7|)
  (|mk/Cons| |η-6| |η-7|))

(defun |fn-35| (|x-11|)
  |x-11|)

(defun |id-2| (|x-3|)
  |x-3|)

(defun |both-13| (|q-14|)
  (let* ((|fst-15| (car |q-14|))
         (|snd-16| (cdr |q-14|))
         (|app-17| (gapply1 |fst-15| |snd-16|))
         (|app-18| (gapply1 |fst-15| t)))
     (cons |app-17| |app-18|)))

(defun |firstBoth-20| (|l-21|)
  (case (|List/tag| |l-21|)
    (0
      (cons 0 nil))
    (1
      (let* ((|f-23| (|Cons/f0| |l-21|))
             (|f-24| (|Cons/f1| |l-21|)))
         (let* ((|app-25| (gapply1 |f-23| 1))
                (|app-26| (gapply1 |f-23| t)))
            (cons |app-25| |app-26|))))
    (t (error "unreachable"))))

(defparameter |consP-4|
  (%clos (function |Cons-34|) 2))

(defparameter |p-9|
  (let* ((|fn-10| (%clos (function |fn-35|) 1))) (cons |fn-10| 1)))

(defparameter |main-28|
  (let* ((|app-29| (|both-13| |p-9|))
         (|con-30| (|mk/Nil|))
         (|app-31| (|Cons-34| (%clos (function |id-2|) 1) |con-30|))
         (|app-32| (|firstBoth-20| |app-31|)))
     (cons |app-29| |app-32|)))

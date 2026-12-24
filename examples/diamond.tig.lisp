;; == System F IR ==

let i_C_0 : C Int = C@Int fun x : Int => x

let i_D_0 : D Int = D@Int fun x : Int => x

let i_C_1 : ∀a [C a, D a], C (Box a) =
  Λ a.
    fun d_C_0 : C a =>
      fun d_D_1 : D a =>
        C@(Box a)
          fun ?x₀ : Box a =>
            match ?x₀ with
            | Box x => d_D_1[0, d]@a x

let i_D_1 : ∀a [C a, D a], D (Box a) =
  Λ a.
    fun d_C_0 : C a =>
      fun d_D_1 : D a =>
        D@(Box a)
          fun ?x₀ : Box a =>
            match ?x₀ with
            | Box x => d_C_0[0, c]@a x

let main : Int =
  let rd_C_0 : C Int = i_C_0
  and rd_D_1 : D Int = i_D_0
  and rd_C_2 : C (Box Int) = i_C_1@Int rd_C_0 rd_D_1
  and rd_D_3 : D (Box Int) = i_D_1@Int rd_C_0 rd_D_1
  and rd_C_4 : C (Box (Box Int)) = i_C_1@(Box Int) rd_C_2 rd_D_3
  and rd_D_5 : D (Box (Box Int)) = i_D_1@(Box Int) rd_C_2 rd_D_3
  and rd_C_6 : C (Box (Box (Box Int))) = i_C_1@(Box (Box Int)) rd_C_4 rd_D_5
  and rd_D_7 : D (Box (Box (Box Int))) = i_D_1@(Box (Box Int)) rd_C_4 rd_D_5
  and rd_C_8 : C (Box (Box (Box (Box Int)))) =
    i_C_1@(Box (Box (Box Int))) rd_C_6 rd_D_7
  and rd_D_9 : D (Box (Box (Box (Box Int)))) =
    i_D_1@(Box (Box (Box Int))) rd_C_6 rd_D_7
  and rd_C_10 : C (Box (Box (Box (Box (Box Int))))) =
    i_C_1@(Box (Box (Box (Box Int)))) rd_C_8 rd_D_9
  and rd_D_11 : D (Box (Box (Box (Box (Box Int))))) =
    i_D_1@(Box (Box (Box (Box Int)))) rd_C_8 rd_D_9
  and rd_C_12 : C (Box (Box (Box (Box (Box (Box Int)))))) =
    i_C_1@(Box (Box (Box (Box (Box Int))))) rd_C_10 rd_D_11
  and rd_D_13 : D (Box (Box (Box (Box (Box (Box Int)))))) =
    i_D_1@(Box (Box (Box (Box (Box Int))))) rd_C_10 rd_D_11
  and rd_C_14 : C (Box (Box (Box (Box (Box (Box (Box Int))))))) =
    i_C_1@(Box (Box (Box (Box (Box (Box Int)))))) rd_C_12 rd_D_13
  and rd_D_15 : D (Box (Box (Box (Box (Box (Box (Box Int))))))) =
    i_D_1@(Box (Box (Box (Box (Box (Box Int)))))) rd_C_12 rd_D_13
  and rd_C_16 : C (Box (Box (Box (Box (Box (Box (Box (Box Int)))))))) =
    i_C_1@(Box (Box (Box (Box (Box (Box (Box Int))))))) rd_C_14 rd_D_15
  and rd_D_17 : D (Box (Box (Box (Box (Box (Box (Box (Box Int)))))))) =
    i_D_1@(Box (Box (Box (Box (Box (Box (Box Int))))))) rd_C_14 rd_D_15
  and rd_C_18 : C (Box (Box (Box (Box (Box (Box (Box (Box (Box Int))))))))) =
    i_C_1@(Box (Box (Box (Box (Box (Box (Box (Box Int)))))))) rd_C_16 rd_D_17
  and rd_D_19 : D (Box (Box (Box (Box (Box (Box (Box (Box (Box Int))))))))) =
    i_D_1@(Box (Box (Box (Box (Box (Box (Box (Box Int)))))))) rd_C_16 rd_D_17
  and rd_C_20
    : C (Box (Box (Box (Box (Box (Box (Box (Box (Box (Box Int)))))))))) =
    i_C_1@(Box (Box (Box (Box (Box (Box (Box (Box (Box Int))))))))) rd_C_18
      rd_D_19
  and rd_D_21
    : D (Box (Box (Box (Box (Box (Box (Box (Box (Box (Box Int)))))))))) =
    i_D_1@(Box (Box (Box (Box (Box (Box (Box (Box (Box Int))))))))) rd_C_18
      rd_D_19
  and rd_C_22
    : C (Box (Box (Box (Box (Box (Box (Box (Box (Box (Box (Box Int))))))))))) =
    i_C_1@(Box (Box (Box (Box (Box (Box (Box (Box (Box (Box Int))))))))))
      rd_C_20
      rd_D_21
  and rd_D_23
    : D (Box (Box (Box (Box (Box (Box (Box (Box (Box (Box (Box Int))))))))))) =
    i_D_1@(Box (Box (Box (Box (Box (Box (Box (Box (Box (Box Int))))))))))
      rd_C_20
      rd_D_21
  and rd_C_24
    : C
      (Box
         (Box
            (Box (Box (Box (Box (Box (Box (Box (Box (Box (Box Int)))))))))))) =
    i_C_1@(Box (Box (Box (Box (Box (Box (Box (Box (Box (Box (Box Int)))))))))))
      rd_C_22
      rd_D_23
  and rd_D_25
    : D
      (Box
         (Box
            (Box (Box (Box (Box (Box (Box (Box (Box (Box (Box Int)))))))))))) =
    i_D_1@(Box (Box (Box (Box (Box (Box (Box (Box (Box (Box (Box Int)))))))))))
      rd_C_22
      rd_D_23
  and rd_C_26
    : C
      (Box
         (Box
            (Box
               (Box
                  (Box
                     (Box (Box (Box (Box (Box (Box (Box (Box Int))))))))))))) =
    i_C_1@(Box
       (Box (Box (Box (Box (Box (Box (Box (Box (Box (Box (Box Int))))))))))))
      rd_C_24
      rd_D_25
  and rd_D_27
    : D
      (Box
         (Box
            (Box
               (Box
                  (Box
                     (Box (Box (Box (Box (Box (Box (Box (Box Int))))))))))))) =
    i_D_1@(Box
       (Box (Box (Box (Box (Box (Box (Box (Box (Box (Box (Box Int))))))))))))
      rd_C_24
      rd_D_25
  and rd_C_28
    : C
      (Box
         (Box
            (Box
               (Box
                  (Box
                     (Box
                        (Box
                           (Box
                              (Box (Box (Box (Box (Box (Box Int)))))))))))))) =
    i_C_1@(Box
       (Box
          (Box
             (Box (Box (Box (Box (Box (Box (Box (Box (Box (Box Int)))))))))))))
      rd_C_26
      rd_D_27
  and rd_D_29
    : D
      (Box
         (Box
            (Box
               (Box
                  (Box
                     (Box
                        (Box
                           (Box
                              (Box (Box (Box (Box (Box (Box Int)))))))))))))) =
    i_D_1@(Box
       (Box
          (Box
             (Box (Box (Box (Box (Box (Box (Box (Box (Box (Box Int)))))))))))))
      rd_C_26
      rd_D_27
  and rd_C_30
    : C
      (Box
         (Box
            (Box
               (Box
                  (Box
                     (Box
                        (Box
                           (Box
                              (Box
                                 (Box
                                    (Box
                                       (Box (Box (Box (Box Int))))))))))))))) =
    i_C_1@(Box
       (Box
          (Box
             (Box
                (Box
                   (Box
                      (Box (Box (Box (Box (Box (Box (Box (Box Int))))))))))))))
      rd_C_28
      rd_D_29
  and rd_D_31
    : D
      (Box
         (Box
            (Box
               (Box
                  (Box
                     (Box
                        (Box
                           (Box
                              (Box
                                 (Box
                                    (Box
                                       (Box (Box (Box (Box Int))))))))))))))) =
    i_D_1@(Box
       (Box
          (Box
             (Box
                (Box
                   (Box
                      (Box (Box (Box (Box (Box (Box (Box (Box Int))))))))))))))
      rd_C_28
      rd_D_29
  and rd_C_32
    : C
      (Box
         (Box
            (Box
               (Box
                  (Box
                     (Box
                        (Box
                           (Box
                              (Box
                                 (Box
                                    (Box
                                       (Box
                                          (Box
                                             (Box
                                                (Box (Box Int)))))))))))))))) =
    i_C_1@(Box
       (Box
          (Box
             (Box
                (Box
                   (Box
                      (Box
                         (Box
                            (Box
                               (Box (Box (Box (Box (Box (Box Int)))))))))))))))
      rd_C_30
      rd_D_31
  and rd_D_33
    : D
      (Box
         (Box
            (Box
               (Box
                  (Box
                     (Box
                        (Box
                           (Box
                              (Box
                                 (Box
                                    (Box
                                       (Box
                                          (Box
                                             (Box
                                                (Box (Box Int)))))))))))))))) =
    i_D_1@(Box
       (Box
          (Box
             (Box
                (Box
                   (Box
                      (Box
                         (Box
                            (Box
                               (Box (Box (Box (Box (Box (Box Int)))))))))))))))
      rd_C_30
      rd_D_31
  and rd_C_34
    : C
      (Box
         (Box
            (Box
               (Box
                  (Box
                     (Box
                        (Box
                           (Box
                              (Box
                                 (Box
                                    (Box
                                       (Box
                                          (Box
                                             (Box
                                                (Box
                                                   (Box
                                                      (Box
                                                         Int))))))))))))))))) =
    i_C_1@(Box
       (Box
          (Box
             (Box
                (Box
                   (Box
                      (Box
                         (Box
                            (Box
                               (Box
                                  (Box
                                     (Box
                                        (Box (Box (Box (Box Int))))))))))))))))
      rd_C_32
      rd_D_33
  and rd_D_35
    : D
      (Box
         (Box
            (Box
               (Box
                  (Box
                     (Box
                        (Box
                           (Box
                              (Box
                                 (Box
                                    (Box
                                       (Box
                                          (Box
                                             (Box
                                                (Box
                                                   (Box
                                                      (Box
                                                         Int))))))))))))))))) =
    i_D_1@(Box
       (Box
          (Box
             (Box
                (Box
                   (Box
                      (Box
                         (Box
                            (Box
                               (Box
                                  (Box
                                     (Box
                                        (Box (Box (Box (Box Int))))))))))))))))
      rd_C_32
      rd_D_33
  and rd_C_36
    : C
      (Box
         (Box
            (Box
               (Box
                  (Box
                     (Box
                        (Box
                           (Box
                              (Box
                                 (Box
                                    (Box
                                       (Box
                                          (Box
                                             (Box
                                                (Box
                                                   (Box
                                                      (Box
                                                         (Box
                                                            Int)))))))))))))))))) =
    i_C_1@(Box
       (Box
          (Box
             (Box
                (Box
                   (Box
                      (Box
                         (Box
                            (Box
                               (Box
                                  (Box
                                     (Box
                                        (Box
                                           (Box
                                              (Box
                                                 (Box (Box Int)))))))))))))))))
      rd_C_34
      rd_D_35
  and rd_D_37
    : D
      (Box
         (Box
            (Box
               (Box
                  (Box
                     (Box
                        (Box
                           (Box
                              (Box
                                 (Box
                                    (Box
                                       (Box
                                          (Box
                                             (Box
                                                (Box
                                                   (Box
                                                      (Box
                                                         (Box
                                                            Int)))))))))))))))))) =
    i_D_1@(Box
       (Box
          (Box
             (Box
                (Box
                   (Box
                      (Box
                         (Box
                            (Box
                               (Box
                                  (Box
                                     (Box
                                        (Box
                                           (Box
                                              (Box
                                                 (Box (Box Int)))))))))))))))))
      rd_C_34
      rd_D_35
  and rd_C_38
    : C
      (Box
         (Box
            (Box
               (Box
                  (Box
                     (Box
                        (Box
                           (Box
                              (Box
                                 (Box
                                    (Box
                                       (Box
                                          (Box
                                             (Box
                                                (Box
                                                   (Box
                                                      (Box
                                                         (Box
                                                            (Box
                                                               Int))))))))))))))))))) =
    i_C_1@(Box
       (Box
          (Box
             (Box
                (Box
                   (Box
                      (Box
                         (Box
                            (Box
                               (Box
                                  (Box
                                     (Box
                                        (Box
                                           (Box
                                              (Box
                                                 (Box
                                                    (Box
                                                       (Box
                                                          Int))))))))))))))))))
      rd_C_36
      rd_D_37
  and rd_D_39
    : D
      (Box
         (Box
            (Box
               (Box
                  (Box
                     (Box
                        (Box
                           (Box
                              (Box
                                 (Box
                                    (Box
                                       (Box
                                          (Box
                                             (Box
                                                (Box
                                                   (Box
                                                      (Box
                                                         (Box
                                                            (Box
                                                               Int))))))))))))))))))) =
    i_D_1@(Box
       (Box
          (Box
             (Box
                (Box
                   (Box
                      (Box
                         (Box
                            (Box
                               (Box
                                  (Box
                                     (Box
                                        (Box
                                           (Box
                                              (Box
                                                 (Box
                                                    (Box
                                                       (Box
                                                          Int))))))))))))))))))
      rd_C_36
      rd_D_37
  and rd_C_40
    : C
      (Box
         (Box
            (Box
               (Box
                  (Box
                     (Box
                        (Box
                           (Box
                              (Box
                                 (Box
                                    (Box
                                       (Box
                                          (Box
                                             (Box
                                                (Box
                                                   (Box
                                                      (Box
                                                         (Box
                                                            (Box
                                                               (Box
                                                                  Int)))))))))))))))))))) =
    i_C_1@(Box
       (Box
          (Box
             (Box
                (Box
                   (Box
                      (Box
                         (Box
                            (Box
                               (Box
                                  (Box
                                     (Box
                                        (Box
                                           (Box
                                              (Box
                                                 (Box
                                                    (Box
                                                       (Box
                                                          (Box
                                                             Int)))))))))))))))))))
      rd_C_38
      rd_D_39
  and rd_D_41
    : D
      (Box
         (Box
            (Box
               (Box
                  (Box
                     (Box
                        (Box
                           (Box
                              (Box
                                 (Box
                                    (Box
                                       (Box
                                          (Box
                                             (Box
                                                (Box
                                                   (Box
                                                      (Box
                                                         (Box
                                                            (Box
                                                               (Box
                                                                  Int)))))))))))))))))))) =
    i_D_1@(Box
       (Box
          (Box
             (Box
                (Box
                   (Box
                      (Box
                         (Box
                            (Box
                               (Box
                                  (Box
                                     (Box
                                        (Box
                                           (Box
                                              (Box
                                                 (Box
                                                    (Box
                                                       (Box
                                                          (Box
                                                             Int)))))))))))))))))))
      rd_C_38
      rd_D_39
  and rd_C_42
    : C
      (Box
         (Box
            (Box
               (Box
                  (Box
                     (Box
                        (Box
                           (Box
                              (Box
                                 (Box
                                    (Box
                                       (Box
                                          (Box
                                             (Box
                                                (Box
                                                   (Box
                                                      (Box
                                                         (Box
                                                            (Box
                                                               (Box
                                                                  (Box
                                                                     Int))))))))))))))))))))) =
    i_C_1@(Box
       (Box
          (Box
             (Box
                (Box
                   (Box
                      (Box
                         (Box
                            (Box
                               (Box
                                  (Box
                                     (Box
                                        (Box
                                           (Box
                                              (Box
                                                 (Box
                                                    (Box
                                                       (Box
                                                          (Box
                                                             (Box
                                                                Int))))))))))))))))))))
      rd_C_40
      rd_D_41
  and rd_D_43
    : D
      (Box
         (Box
            (Box
               (Box
                  (Box
                     (Box
                        (Box
                           (Box
                              (Box
                                 (Box
                                    (Box
                                       (Box
                                          (Box
                                             (Box
                                                (Box
                                                   (Box
                                                      (Box
                                                         (Box
                                                            (Box
                                                               (Box
                                                                  (Box
                                                                     Int))))))))))))))))))))) =
    i_D_1@(Box
       (Box
          (Box
             (Box
                (Box
                   (Box
                      (Box
                         (Box
                            (Box
                               (Box
                                  (Box
                                     (Box
                                        (Box
                                           (Box
                                              (Box
                                                 (Box
                                                    (Box
                                                       (Box
                                                          (Box
                                                             (Box
                                                                Int))))))))))))))))))))
      rd_C_40
      rd_D_41
  and rd_C_44
    : C
      (Box
         (Box
            (Box
               (Box
                  (Box
                     (Box
                        (Box
                           (Box
                              (Box
                                 (Box
                                    (Box
                                       (Box
                                          (Box
                                             (Box
                                                (Box
                                                   (Box
                                                      (Box
                                                         (Box
                                                            (Box
                                                               (Box
                                                                  (Box
                                                                     (Box
                                                                        Int)))))))))))))))))))))) =
    i_C_1@(Box
       (Box
          (Box
             (Box
                (Box
                   (Box
                      (Box
                         (Box
                            (Box
                               (Box
                                  (Box
                                     (Box
                                        (Box
                                           (Box
                                              (Box
                                                 (Box
                                                    (Box
                                                       (Box
                                                          (Box
                                                             (Box
                                                                (Box
                                                                   Int)))))))))))))))))))))
      rd_C_42
      rd_D_43
  in rd_C_44[0, c]@(Box
        (Box
           (Box
              (Box
                 (Box
                    (Box
                       (Box
                          (Box
                             (Box
                                (Box
                                   (Box
                                      (Box
                                         (Box
                                            (Box
                                               (Box
                                                  (Box
                                                     (Box
                                                        (Box
                                                           (Box
                                                              (Box
                                                                 (Box
                                                                    (Box
                                                                       Int))))))))))))))))))))))
       (Box@(Box
           (Box
              (Box
                 (Box
                    (Box
                       (Box
                          (Box
                             (Box
                                (Box
                                   (Box
                                      (Box
                                         (Box
                                            (Box
                                               (Box
                                                  (Box
                                                     (Box
                                                        (Box
                                                           (Box
                                                              (Box
                                                                 (Box
                                                                    (Box
                                                                       Int)))))))))))))))))))))
          (Box@(Box
              (Box
                 (Box
                    (Box
                       (Box
                          (Box
                             (Box
                                (Box
                                   (Box
                                      (Box
                                         (Box
                                            (Box
                                               (Box
                                                  (Box
                                                     (Box
                                                        (Box
                                                           (Box
                                                              (Box
                                                                 (Box
                                                                    (Box
                                                                       Int))))))))))))))))))))
             (Box@(Box
                 (Box
                    (Box
                       (Box
                          (Box
                             (Box
                                (Box
                                   (Box
                                      (Box
                                         (Box
                                            (Box
                                               (Box
                                                  (Box
                                                     (Box
                                                        (Box
                                                           (Box
                                                              (Box
                                                                 (Box
                                                                    (Box
                                                                       Int)))))))))))))))))))
                (Box@(Box
                    (Box
                       (Box
                          (Box
                             (Box
                                (Box
                                   (Box
                                      (Box
                                         (Box
                                            (Box
                                               (Box
                                                  (Box
                                                     (Box
                                                        (Box
                                                           (Box
                                                              (Box
                                                                 (Box
                                                                    (Box
                                                                       Int))))))))))))))))))
                   (Box@(Box
                       (Box
                          (Box
                             (Box
                                (Box
                                   (Box
                                      (Box
                                         (Box
                                            (Box
                                               (Box
                                                  (Box
                                                     (Box
                                                        (Box
                                                           (Box
                                                              (Box
                                                                 (Box
                                                                    (Box
                                                                       Int)))))))))))))))))
                      (Box@(Box
                          (Box
                             (Box
                                (Box
                                   (Box
                                      (Box
                                         (Box
                                            (Box
                                               (Box
                                                  (Box
                                                     (Box
                                                        (Box
                                                           (Box
                                                              (Box
                                                                 (Box
                                                                    (Box
                                                                       Int))))))))))))))))
                         (Box@(Box
                             (Box
                                (Box
                                   (Box
                                      (Box
                                         (Box
                                            (Box
                                               (Box
                                                  (Box
                                                     (Box
                                                        (Box
                                                           (Box
                                                              (Box
                                                                 (Box
                                                                    (Box
                                                                       Int)))))))))))))))
                            (Box@(Box
                                (Box
                                   (Box
                                      (Box
                                         (Box
                                            (Box
                                               (Box
                                                  (Box
                                                     (Box
                                                        (Box
                                                           (Box
                                                              (Box
                                                                 (Box
                                                                    (Box
                                                                       Int))))))))))))))
                               (Box@(Box
                                   (Box
                                      (Box
                                         (Box
                                            (Box
                                               (Box
                                                  (Box
                                                     (Box
                                                        (Box
                                                           (Box
                                                              (Box
                                                                 (Box
                                                                    (Box
                                                                       Int)))))))))))))
                                  (Box@(Box
                                      (Box
                                         (Box
                                            (Box
                                               (Box
                                                  (Box
                                                     (Box
                                                        (Box
                                                           (Box
                                                              (Box
                                                                 (Box
                                                                    (Box
                                                                       Int))))))))))))
                                     (Box@(Box
                                         (Box
                                            (Box
                                               (Box
                                                  (Box
                                                     (Box
                                                        (Box
                                                           (Box
                                                              (Box
                                                                 (Box
                                                                    (Box
                                                                       Int)))))))))))
                                        (Box@(Box
                                            (Box
                                               (Box
                                                  (Box
                                                     (Box
                                                        (Box
                                                           (Box
                                                              (Box
                                                                 (Box
                                                                    (Box
                                                                       Int))))))))))
                                           (Box@(Box
                                               (Box
                                                  (Box
                                                     (Box
                                                        (Box
                                                           (Box
                                                              (Box
                                                                 (Box
                                                                    (Box
                                                                       Int)))))))))
                                              (Box@(Box
                                                  (Box
                                                     (Box
                                                        (Box
                                                           (Box
                                                              (Box
                                                                 (Box
                                                                    (Box
                                                                       Int))))))))
                                                 (Box@(Box
                                                     (Box
                                                        (Box
                                                           (Box
                                                              (Box
                                                                 (Box
                                                                    (Box
                                                                       Int)))))))
                                                    (Box@(Box
                                                        (Box
                                                           (Box
                                                              (Box
                                                                 (Box
                                                                    (Box
                                                                       Int))))))
                                                       (Box@(Box
                                                           (Box
                                                              (Box
                                                                 (Box
                                                                    (Box
                                                                       Int)))))
                                                          (Box@(Box
                                                              (Box
                                                                 (Box
                                                                    (Box Int))))
                                                             (Box@(Box
                                                                 (Box
                                                                    (Box Int)))
                                                                (Box@(Box
                                                                    (Box Int))
                                                                   (Box@(Box
                                                                       Int)
                                                                      (Box@Int
                                                                         1))))))))))))))))))))))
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


; gapply
(defun gapply1 (c a1)
  (if (eql (clos-arity c) 1)
    (funcall (clos-fn c) a1)
    (%apply-slow c (list a1))))

; ftype
(declaim (ftype (function (integer) integer) |fn-96|))

(declaim (ftype (function (integer) integer) |fn-97|))

(declaim (ftype (function (t t) integer) |fn-98|))

(declaim (ftype (function (t t) integer) |fn-99|))

(declaim (type integer |main-28|))

; body
(defun |fn-96| (|x-4|)
  |x-4|)

(defun |fn-97| (|x-8|)
  |x-8|)

(defun |fn-98| (|d_D_1-12| |?x₀-14|)
  (gapply1 |d_D_1-12| |?x₀-14|))

(defun |fn-99| (|d_C_0-20| |?x₀-23|)
  (gapply1 |d_C_0-20| |?x₀-23|))

(defun |i_C_1-10| (|d_C_0-11| |d_D_1-12|)
  (%clos (lambda (|g0|)
      (|fn-98| |d_D_1-12| |g0|))
    1))

(defun |i_D_1-19| (|d_C_0-20| |d_D_1-21|)
  (%clos (lambda (|g1|)
      (|fn-99| |d_C_0-20| |g1|))
    1))

(defparameter |i_C_0-2|
  (%clos (function |fn-96|) 1))

(defparameter |i_D_0-6|
  (%clos (function |fn-97|) 1))

(defparameter |main-28|
  (let* ((|app-29| (|i_C_1-10| |i_C_0-2| |i_D_0-6|))
         (|app-30| (|i_D_1-19| |i_C_0-2| |i_D_0-6|))
         (|app-31| (|i_C_1-10| |app-29| |app-30|))
         (|app-32| (|i_D_1-19| |app-29| |app-30|))
         (|app-33| (|i_C_1-10| |app-31| |app-32|))
         (|app-34| (|i_D_1-19| |app-31| |app-32|))
         (|app-35| (|i_C_1-10| |app-33| |app-34|))
         (|app-36| (|i_D_1-19| |app-33| |app-34|))
         (|app-37| (|i_C_1-10| |app-35| |app-36|))
         (|app-38| (|i_D_1-19| |app-35| |app-36|))
         (|app-39| (|i_C_1-10| |app-37| |app-38|))
         (|app-40| (|i_D_1-19| |app-37| |app-38|))
         (|app-41| (|i_C_1-10| |app-39| |app-40|))
         (|app-42| (|i_D_1-19| |app-39| |app-40|))
         (|app-43| (|i_C_1-10| |app-41| |app-42|))
         (|app-44| (|i_D_1-19| |app-41| |app-42|))
         (|app-45| (|i_C_1-10| |app-43| |app-44|))
         (|app-46| (|i_D_1-19| |app-43| |app-44|))
         (|app-47| (|i_C_1-10| |app-45| |app-46|))
         (|app-48| (|i_D_1-19| |app-45| |app-46|))
         (|app-49| (|i_C_1-10| |app-47| |app-48|))
         (|app-50| (|i_D_1-19| |app-47| |app-48|))
         (|app-51| (|i_C_1-10| |app-49| |app-50|))
         (|app-52| (|i_D_1-19| |app-49| |app-50|))
         (|app-53| (|i_C_1-10| |app-51| |app-52|))
         (|app-54| (|i_D_1-19| |app-51| |app-52|))
         (|app-55| (|i_C_1-10| |app-53| |app-54|))
         (|app-56| (|i_D_1-19| |app-53| |app-54|))
         (|app-57| (|i_C_1-10| |app-55| |app-56|))
         (|app-58| (|i_D_1-19| |app-55| |app-56|))
         (|app-59| (|i_C_1-10| |app-57| |app-58|))
         (|app-60| (|i_D_1-19| |app-57| |app-58|))
         (|app-61| (|i_C_1-10| |app-59| |app-60|))
         (|app-62| (|i_D_1-19| |app-59| |app-60|))
         (|app-63| (|i_C_1-10| |app-61| |app-62|))
         (|app-64| (|i_D_1-19| |app-61| |app-62|))
         (|app-65| (|i_C_1-10| |app-63| |app-64|))
         (|app-66| (|i_D_1-19| |app-63| |app-64|))
         (|app-67| (|i_C_1-10| |app-65| |app-66|))
         (|app-68| (|i_D_1-19| |app-65| |app-66|))
         (|app-69| (|i_C_1-10| |app-67| |app-68|))
         (|app-70| (|i_D_1-19| |app-67| |app-68|))
         (|app-71| (|i_C_1-10| |app-69| |app-70|))
         (|con-73| 1))
     (gapply1 |app-71| |con-73|)))

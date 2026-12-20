;; == System F IR ==

let prInt : Int → Unit = pprint

let print : String → String = princ

let i_Nat-Indexed_0 : Nat-Indexed Int = Nat-Indexed@Int fun x : Int => x

let i_Nat-Indexed_1 : ∀ρ [Nat-Indexed ρ], Nat-Indexed (Int → ρ) =
  Λ ρ.
    fun d_Nat-Indexed_0 : Nat-Indexed ρ =>
      Nat-Indexed@(Int → ρ)
        fun acc : Int => fun x : Int => d_Nat-Indexed_0[0, ofNat]@ρ (add acc x)

let +-variadic : ∀α [Nat-Indexed α], α =
  Λ α. fun d_Nat-Indexed_0 : Nat-Indexed α => d_Nat-Indexed_0[0, ofNat]@α 0

let main : Int =
  let rd_Nat-Indexed_0 : Nat-Indexed Int = i_Nat-Indexed_0
  and rd_Nat-Indexed_1 : Nat-Indexed (Int → Int) =
    i_Nat-Indexed_1@Int rd_Nat-Indexed_0
  and rd_Nat-Indexed_2 : Nat-Indexed (Int → Int → Int) =
    i_Nat-Indexed_1@(Int → Int) rd_Nat-Indexed_1
  and rd_Nat-Indexed_3 : Nat-Indexed (Int → Int → Int → Int) =
    i_Nat-Indexed_1@(Int → Int → Int) rd_Nat-Indexed_2
  and rd_Nat-Indexed_4 : Nat-Indexed (Int → Int → Int → Int → Int) =
    i_Nat-Indexed_1@(Int → Int → Int → Int) rd_Nat-Indexed_3
  in let x : ∀α [Nat-Indexed (Int → α)], α =
       Λ α.
         fun d_Nat-Indexed_0 : Nat-Indexed (Int → α) =>
           +-variadic@(Int → α) d_Nat-Indexed_0 11
     and y : ∀β [Nat-Indexed (Int → Int → Int → β)], β =
       Λ β.
         fun d_Nat-Indexed_0 : Nat-Indexed (Int → Int → Int → β) =>
           +-variadic@(Int → Int → Int → β) d_Nat-Indexed_0 1 2 3
     and z : ∀γ [Nat-Indexed (Int → Int → Int → Int → γ)], γ =
       Λ γ.
         fun d_Nat-Indexed_0 : Nat-Indexed (Int → Int → Int → Int → γ) =>
           +-variadic@(Int → Int → Int → Int → γ) d_Nat-Indexed_0 1 2 3 4
     in let _ : Unit = prInt (x@Int rd_Nat-Indexed_1)
        in let _ : String = print " + "
           in let _ : Unit = prInt (y@Int rd_Nat-Indexed_3)
              in let _ : String = print " + "
                 in let _ : Unit = prInt (z@Int rd_Nat-Indexed_4)
                    in let _ : String = print " = "
                       in add
                            (add (x@Int rd_Nat-Indexed_1)
                               (y@Int rd_Nat-Indexed_3))
                            (z@Int rd_Nat-Indexed_4)
;; == TCNF IR ==

let prInt#2/1 (η#3 : Int) : Unit = let ffi#4 : Unit = @pprint(#3) in ret #4

let print#5/1 (η#6 : String) : String =
  let ffi#7 : String = @princ(#6) in ret #7

let i_Nat-Indexed_0#8/0 : Nat-Indexed Int =
  let fn#9 (x#10 : Int) : Int = ret #10
  let con#11 : Nat-Indexed Int = Nat-Indexed⟦#9⟧ in ret #11

let i_Nat-Indexed_1#12/1 (d_Nat-Indexed_0#13 : Nat-Indexed ρ)
  : Nat-Indexed (Int → ρ) =
  let fn#14 (acc#15 : Int, x#16 : Int) : ρ =
    let pr#17 : Int → ρ = #13@Nat-Indexed[0]
    let π#18 : Int = ADD(#15, #16)
    let app#19 : ρ = #17(#18) in ret #19
  let con#20 : Nat-Indexed (Int → ρ) = Nat-Indexed⟦#14⟧ in ret #20

let +-variadic#21/1 (d_Nat-Indexed_0#22 : Nat-Indexed α) : α =
  let pr#23 : Int → α = #22@Nat-Indexed[0]
  let app#24 : α = #23(0) in ret #24

let main#25/0 : Int =
  let app#26 : Nat-Indexed (Int → Int) = #12(#8)
  let app#27 : Nat-Indexed (Int → Int → Int) = #12(#26)
  let app#28 : Nat-Indexed (Int → Int → Int → Int) = #12(#27)
  let app#29 : Nat-Indexed (Int → Int → Int → Int → Int) = #12(#28)
  let fn#30 (d_Nat-Indexed_0#31 : Nat-Indexed (Int → α)) : α =
    let app#32 : α = #21(#31)
    let app#33 : α = #32(11) in ret #33
  let fn#34 (d_Nat-Indexed_0#35 : Nat-Indexed (Int → Int → Int → β)) : β =
    let app#36 : Int → Int → β = #21(#35)
    let app#37 : β = #36(1, 2)
    let app#38 : β = #37(3) in ret #38
  let fn#39 (d_Nat-Indexed_0#40 : Nat-Indexed (Int → Int → Int → Int → γ)) : γ =
    let app#41 : Int → Int → Int → γ = #21(#40)
    let app#42 : γ = #41(1, 2, 3)
    let app#43 : γ = #42(4) in ret #43
  let app#44 : Int = #30(#26)
  let app#45 : Unit = #2(#44)
  let app#46 : String = #5(" + ")
  let app#47 : Int = #34(#28)
  let app#48 : Unit = #2(#47)
  let app#49 : String = #5(" + ")
  let app#50 : Int = #39(#29)
  let app#51 : Unit = #2(#50)
  let app#52 : String = #5(" = ")
  let app#53 : Int = #30(#26)
  let app#54 : Int = #34(#28)
  let π#55 : Int = ADD(#53, #54)
  let app#56 : Int = #39(#29)
  let π#57 : Int = ADD(#55, #56) in ret #57
;; == TCNF CC & Optimize'd ==

let fn#58/1 (x#10 : Int) : Int = ret #10

let fn#59/3 (d_Nat-Indexed_0#13 : Nat-Indexed ρ, acc#15 : Int, x#16 : Int) : ρ =
  let π#18 : Int = ADD(#15, #16)
  let app#19 : ρ = #13(#18) in ret #19

let fn#60/1 (d_Nat-Indexed_0#31 : Nat-Indexed (Int → α)) : α =
  let app#32 : α = #21(#31)
  let app#33 : α = #32(11) in ret #33

let fn#61/1 (d_Nat-Indexed_0#35 : Nat-Indexed (Int → Int → Int → β)) : β =
  let app#36 : Int → Int → β = #21(#35)
  let app#37 : β = #36(1, 2)
  let app#38 : β = #37(3) in ret #38

let fn#62/1 (d_Nat-Indexed_0#40 : Nat-Indexed (Int → Int → Int → Int → γ)) : γ =
  let app#41 : Int → Int → Int → γ = #21(#40)
  let app#42 : γ = #41(1, 2, 3)
  let app#43 : γ = #42(4) in ret #43

let prInt#2/1 (η#3 : Int) : Unit = let ffi#4 : Unit = @pprint(#3) in ret #4

let print#5/1 (η#6 : String) : String =
  let ffi#7 : String = @princ(#6) in ret #7

let i_Nat-Indexed_0#8/0 : Nat-Indexed Int =
  let fn#9 : Int → Int = 𝐂⟦58⟧ in ret #9

let i_Nat-Indexed_1#12/1 (d_Nat-Indexed_0#13 : Nat-Indexed ρ)
  : Nat-Indexed (Int → ρ) = let fn#14 : Int → Int → ρ = 𝐂⟦59 | #13⟧ in ret #14

let +-variadic#21/1 (d_Nat-Indexed_0#22 : Nat-Indexed α) : α =
  let app#24 : α = #22(0) in ret #24

let main#25/0 : Int =
  let app#26 : Nat-Indexed (Int → Int) = #12(#8)
  let app#27 : Nat-Indexed (Int → Int → Int) = #12(#26)
  let app#28 : Nat-Indexed (Int → Int → Int → Int) = #12(#27)
  let app#29 : Nat-Indexed (Int → Int → Int → Int → Int) = #12(#28)
  let app#44 : Int = #60(#26)
  let app#45 : Unit = #2(#44)
  let app#46 : String = #5(" + ")
  let app#47 : Int = #61(#28)
  let app#48 : Unit = #2(#47)
  let app#49 : String = #5(" + ")
  let app#50 : Int = #62(#29)
  let app#51 : Unit = #2(#50)
  let app#52 : String = #5(" = ")
  let app#53 : Int = #60(#26)
  let app#54 : Int = #61(#28)
  let π#55 : Int = ADD(#53, #54)
  let app#56 : Int = #62(#29)
  let π#57 : Int = ADD(#55, #56) in ret #57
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

(defun gapply2 (c a1 a2)
  (if (eql (clos-arity c) 2)
    (funcall (clos-fn c) a1 a2)
    (%apply-slow c (list a1 a2))))

(defun gapply3 (c a1 a2 a3)
  (if (eql (clos-arity c) 3)
    (funcall (clos-fn c) a1 a2 a3)
    (%apply-slow c (list a1 a2 a3))))

; ftype
(declaim (ftype (function (integer) integer) |fn-58|))

(declaim (ftype (function (t integer integer) t) |fn-59|))

(declaim (ftype (function (integer) null) |prInt-2|))

(declaim (ftype (function (string) string) |print-5|))

(declaim (type integer |main-25|))

; body
(defun |fn-58| (|x-10|)
  |x-10|)

(defun |fn-59| (|d_Nat-Indexed_0-13| |acc-15| |x-16|)
  (let* ((|π-18| (%int+ |acc-15| |x-16|)))
     (gapply1 |d_Nat-Indexed_0-13| |π-18|)))

(defun |fn-60| (|d_Nat-Indexed_0-31|)
  (let* ((|app-32| (|+-variadic-21| |d_Nat-Indexed_0-31|)))
     (gapply1 |app-32| 11)))

(defun |fn-61| (|d_Nat-Indexed_0-35|)
  (let* ((|app-36| (|+-variadic-21| |d_Nat-Indexed_0-35|))
         (|app-37| (gapply2 |app-36| 1 2)))
     (gapply1 |app-37| 3)))

(defun |fn-62| (|d_Nat-Indexed_0-40|)
  (let* ((|app-41| (|+-variadic-21| |d_Nat-Indexed_0-40|))
         (|app-42| (gapply3 |app-41| 1 2 3)))
     (gapply1 |app-42| 4)))

(defun |prInt-2| (|η-3|)
  (pprint |η-3|))

(defun |print-5| (|η-6|)
  (princ |η-6|))

(defun |i_Nat-Indexed_1-12| (|d_Nat-Indexed_0-13|)
  (%clos (lambda (|g0| |g1|)
      (|fn-59| |d_Nat-Indexed_0-13| |g0| |g1|))
    2))

(defun |+-variadic-21| (|d_Nat-Indexed_0-22|)
  (gapply1 |d_Nat-Indexed_0-22| 0))

(defparameter |i_Nat-Indexed_0-8|
  (%clos (function |fn-58|) 1))

(defparameter |main-25|
  (let* ((|app-26| (|i_Nat-Indexed_1-12| |i_Nat-Indexed_0-8|))
         (|app-27| (|i_Nat-Indexed_1-12| |app-26|))
         (|app-28| (|i_Nat-Indexed_1-12| |app-27|))
         (|app-29| (|i_Nat-Indexed_1-12| |app-28|))
         (|app-44| (|fn-60| |app-26|))
         (|app-45| (|prInt-2| |app-44|))
         (|app-46| (|print-5| " + "))
         (|app-47| (|fn-61| |app-28|))
         (|app-48| (|prInt-2| |app-47|))
         (|app-49| (|print-5| " + "))
         (|app-50| (|fn-62| |app-29|))
         (|app-51| (|prInt-2| |app-50|))
         (|app-52| (|print-5| " = "))
         (|app-53| (|fn-60| |app-26|))
         (|app-54| (|fn-61| |app-28|))
         (|π-55| (%int+ |app-53| |app-54|))
         (|app-56| (|fn-62| |app-29|)))
     (%int+ |π-55| |app-56|)))

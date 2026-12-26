import Tigris.TCNF.interpreter.evalCEK

structure TestSpec where
  name         : String
  path         : System.FilePath
  expected     : String := ""
  interpreted  : TCNF.Interpreter.Value := .unit

open System.FilePath renaming mk -> fp, fileStem -> fn in
def execCases : Array TestSpec :=
--  sources                SBCL ~S output (normalized)       Interpreted Value (evalCEK.lean)
--                         empty to skip
 #[ (cases/"r1"            , r"(42 15 . 2)"                  , .pair
                                                                 (.int 42)
                                                                 (.pair (.int 15) (.int 2))  )
  , (cases/"tc"            , r"5050"                         , .int 5050                     )
  , (cases/"seq"           , r"6"                            , .int 6                        )
  , (cases/"expr"          , r"260"                          , .int 260                      )
  , (cases/"let"           , r"(1 . T)"                      , .pair (.int 1) (.bool true)   )
  , (cases/"nested"        , r"1"                            , .int 1                        )
  , (cases/"hkt-infer"     , r"#S(|c/Some| :|tag| 1 :|f0| 1)", .constr "Some" #[.int 1]      )
  , (cases/"let-outer-pred", r"1"                            , .int 1                        )
  , (cases/"mutual-kinds"  , r"3"                            , .int 3                        )
  , (cases/"abbrev-field"  , r"2"                            , .int 2                        )
  , (cases/"records"       , r"320"                          , .int 320                      )
  , (cases/"unused-param"  , r#"(7 . "list")"#               , .pair (.int 7) (.str "list")  )
  , (cases/"implicit-forall", r"5"                           , .int 5                        )
  , (cases/"primed"        , r"15"                           , .int 15                       )
  , (cases/"let-forms"     , r"48"                           , .int 48                       )
  , (cases/"annotations"   , r"23"                           , .int 23                       )
  , (cases/"alts-layout"   , r"43211"                        , .int 43211                    )
  , (cases/"layout-ops"    , r"5"                            , .int 5                        )
  , (cases/"op-names"      , r"68"                           , .int 68                       )
  , (cases/"op-infix"      , r"77"                           , .int 77                       )
  , (cases/"ctx-binders"   , r"198"                          , .int 198                      )
  , (cases/"scoped-tyvars" , r"105"                          , .int 105                      )
  , (cases/"type-binders"  , r"710"                          , .int 710                      )
  , (examples/"runst"      , r"1"                            , .int 1                        )
  , (examples/"recinst"    , r"9"                            , .int 9                        )
  , (examples/"mutual"     , r"5"                            , .int 5                        )
  , (examples/"where"      , r"50"                           , .int 50                       )
  , (examples/"cont"       , r"42"                           , .int 42                       )
  , (examples/"variadic"   , r"11 + 6 + 10 = 27"             , .int 27                       )
  , (examples/"fun"        , r"(40 . 60)"                    , .pair (.int 40) (.int 60)     )
  , (examples/"neg"        , r"-1"                           , .int (-1)                     )
  , (examples/"diamond"    , r"1"                            , .int 1                        )
  , (examples/"statem"     , r"(42 . 2)"                     , .pair (.int 42) (.int 2)      )
  , (examples/"recency"    , r"(101 . 5)"                    , .pair (.int 101) (.int 5)     )
  , (examples/"rankn"      , r"(1 . T)"                      , .pair (.int 1) (.bool true)   )
  , (examples/"rankn-app"  , r"(1 1 . 1)"                    , .pair
                                                                 (.int 1)
                                                                 (.pair (.int 1) (.int 1))   )
  , (examples/"typeclass0" , r"(3 . 1)"                      , .pair (.int 3) (.int 1)       )
  , (examples/"hkt-eta"    , r"#S(|c/Some| :|tag| 0 :|f0| 3)", .constr "Some" #[.int 3]      )
  , (examples/"rankn-data" , r"((1 . T) 1 . T)"              , .pair (.pair (.int 1) (.bool true))
                                                                 (.pair (.int 1) (.bool true))  )
  , (examples/"impred"     , r"(1 1 1 1 . T)"                , .pair (.int 1)
                                                                 (.pair (.int 1)
                                                                   (.pair (.int 1)
                                                                     (.pair (.int 1) (.bool true))))  )
  , (examples/"let-gen"    , r""
                           , .constr "Mk" #[ .constr "Mk" #[.bool true, .bool false]
                                           , .constr "Mk" #[.bool true, .bool false]]        )]
  |>.map fun (p, s, v) => ⟨name p, p.addExtension "tig", s, v⟩
where examples := fp "examples"
      cases    := fp "tests" / "cases"
      name p   := fn p |>.getD p.toString
in open execCases in
def errorCases : Array TestSpec :=
 #[ (error/"inst"       , "Kind mismatch")
  , (error/"juxta"      , "Kind mismatch")
  , (error/"overapp"    , "Kind mismatch")
  , (error/"infer"      , "Can't unify")
  , (error/"amb2"       , "Can't unify")
  , (error/"amb"        , "Ambiguous: the constraint HEq")
  , (error/"recinst-fun", "Ambiguous: Eq (List")
  , (error/"imp6"       , "Can't unify")
  , (error/"rankn-contra", "Can't unify")
  , (error/"rankn-mv"   , "Can't unify")
  , (error/"impred-share", "Can't unify")
  , (error/"rigid-annot", "Can't unify")
  , (error/"rigid-annot-n", "Can't unify")
  , (error/"skolem-escape", "Rigid type variable escapes")
  , (error/"skolem-pat-annot", "Rigid type variable escapes")
  , (error/"skolem-pat-arg", "Rigid type variable escapes")
  , (error/"let-outer"  , "Can't unify")
  , (error/"let-env-gen", "Can't unify")
  , (error/"undef-type" , "Type\n  Foo\nis not in scope")
  , (error/"unbound-tyvar", "Type variable\n  a\nis not in scope")
  , (error/"mutual-undef", "Type\n  Forist\nis not in scope")
  , (error/"redef-type" , "Type\n  T\nis already declared")
  , (error/"rec-abbrev" , "Type abbreviation\n  T\nrefers to itself")
  , (error/"inst-method", "Invalid instance: shuot is not a method")
  , (error/"inst-ctx-kind", "Kind mismatch")
  , (error/"record-ambiguous", "Invalid record: the fields [x, y] are those of several")
  , (error/"forall-or-nothing", "Type variable\n  b\nis not in scope")
  , (error/"implicit-rigid", "Can't unify")
  , (error/"primed-inner" , "Can't unify")
  , (error/"primed-shared", "Can't unify")
  , (error/"primed-decl"  , "Primed type variable")
  , (error/"rigid-param"  , "Rigid type variable\n  a\nof the annotation would be\n  Int")
  , (error/"rigid-param-same", "Rigid type variables\n  a and b")
  , (error/"rigid-param-ctx", "Rigid type variable\n  a\nof the annotation would need the context")
  , (error/"ctx-missing"  , "Rigid type variable\n  a\nof the annotation would need the context\n  Sh a\nwhich the annotation does not give")
  , (error/"ctx-ambiguous", "Ambiguous: the type variable a of the context [Sh a] does not occur")
  , (error/"fun-ann-unbound", "Type variable\n  a\nis not in scope")
  , (error/"funann-instance", "Can't unify")
  , (error/"ambiguous-patbind", "Ambiguous: the constraint FromI")
  , (error/"ambiguous-primed", "Ambiguous: the constraint Eq 'a of f mentions 'a")
  , (error/"scoped-rigid" , "Can't unify")
  , (error/"scoped-pin"   , "Rigid type variable\n  a\nof the annotation would be\n  Bool")
  , (error/"binders-forall-or-nothing", "Type variable\n  c\nis not in scope")
  -- syntactic restrictions: the parser's message is logged, the error is the parse failure's
  , (error/"letrec-pattern", "unexpected token")
  , (error/"patbind-params", "unexpected token")
  , (error/"binders-first" , "unexpected token")]
  |>.map fun (p, s) => {name := name p, path := p.addExtension "tig", expected := s}
where error := cases/fp "error"

def compileCases : Array TestSpec :=
 #[ "fact", "list", "opt", "op-let", "struct"
  , "typeclass4", "typeclass5", "typeclass6"
  , "hkt-dict-parametricity", "hkt-eager-specialize"
  , "poly-ref", "poly-ref-io", "poly-ref-io-safe"
  , "recinst"]
  |>.map fun n => {name := n, path := execCases.examples / n |>.addExtension "tig"}

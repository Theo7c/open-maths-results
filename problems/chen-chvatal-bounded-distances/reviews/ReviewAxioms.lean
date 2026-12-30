import CCExt.Audit

set_option pp.universes true in
set_option pp.explicit true in
#print CCExt.MainStatement
set_option pp.universes true in
#check @CCExt.exists_gamma
set_option pp.universes true in
#check @CCExt.chen_chvatal_large
set_option pp.explicit true in
#check @CCExt.nonvacuous
#print axioms CCExt.main
#print axioms CCExt.exists_gamma
#print axioms CCExt.chen_chvatal_large
#print axioms CCExt.nonvacuous

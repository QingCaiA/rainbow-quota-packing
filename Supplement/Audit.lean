import Supplement.Boundary
import Lean
open Lean
set_option pp.funBinderTypes true
#print Rainbow.Tiers.UniversalPayments
#print Rainbow.Tiers.exact_cost
#print axioms Rainbow.Tiers.exact_cost
#print Rainbow.Tiers.boundary
#print axioms Rainbow.Tiers.boundary
run_cmd do
  let env ← getEnv
  let mut decls : Std.HashSet Name := {}
  for moduleName in env.header.moduleNames, info in env.header.moduleData do
    if (`Rainbow).isPrefixOf moduleName || (`Supplement).isPrefixOf moduleName then
      for id in info.constNames do decls := decls.insert id
  if decls.isEmpty then throwError "Empty library"
  let action : CollectAxioms.M Unit := decls.toArray.forM CollectAxioms.collect
  let (_, state) := (action.run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unapproved axiom {ax}"
  logInfo m!"PASS transitive axiom audit for {decls.size} declarations, union {state.axioms}"

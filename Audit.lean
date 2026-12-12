import Rainbow
import Lean
open Lean
set_option pp.funBinderTypes true

-- Rainbow.Absorb
#check Rainbow.Cuts.merge_commute
#print axioms Rainbow.Cuts.merge_commute
#check Rainbow.Cuts.with_ready
#print axioms Rainbow.Cuts.with_ready
#check Rainbow.Cuts.packet_progress
#print axioms Rainbow.Cuts.packet_progress
#check Rainbow.Cuts.grow_aux
#print axioms Rainbow.Cuts.grow_aux
#check Rainbow.Cuts.trim_aux
#print axioms Rainbow.Cuts.trim_aux
#check Rainbow.Cuts.reserve_aux
#print axioms Rainbow.Cuts.reserve_aux

-- Rainbow.AnyBudget
#check Rainbow.any_budget
#print axioms Rainbow.any_budget

-- Rainbow.Basic

-- Rainbow.Bundle

-- Rainbow.Charge
#check Rainbow.Tiers.interval_cost
#print axioms Rainbow.Tiers.interval_cost
#check Rainbow.Tiers.volume
#print axioms Rainbow.Tiers.volume
#check Rainbow.Tiers.widths
#print axioms Rainbow.Tiers.widths

-- Rainbow.Coins
#check Rainbow.Tiers.exact_cost
#print axioms Rainbow.Tiers.exact_cost

-- Rainbow.Counts
#check Rainbow.mem_pairs
#print axioms Rainbow.mem_pairs
#check Rainbow.mem_nbr
#print axioms Rainbow.mem_nbr
#check Rainbow.mass_mono
#print axioms Rainbow.mass_mono
#check Rainbow.Caps.sub
#print axioms Rainbow.Caps.sub
#check Rainbow.mass_sum
#print axioms Rainbow.mass_sum
#check Rainbow.mass_le
#print axioms Rainbow.mass_le
#check Rainbow.mass_bound
#print axioms Rainbow.mass_bound
#check Rainbow.mass_rows
#print axioms Rainbow.mass_rows
#check Rainbow.across
#print axioms Rainbow.across
#check Rainbow.degree_bound
#print axioms Rainbow.degree_bound
#check Rainbow.mass_drop
#print axioms Rainbow.mass_drop
#check Rainbow.remove_loss
#print axioms Rainbow.remove_loss

-- Rainbow.Cover
#check Rainbow.Tiers.rect_rows
#print axioms Rainbow.Tiers.rect_rows
#check Rainbow.Tiers.split_mass
#print axioms Rainbow.Tiers.split_mass
#check Rainbow.Tiers.cross_cost
#print axioms Rainbow.Tiers.cross_cost
#check Rainbow.Tiers.Template.relax
#print axioms Rainbow.Tiers.Template.relax

-- Rainbow.Gap
#check Rainbow.Tiers.gap
#print axioms Rainbow.Tiers.gap
#check Rainbow.Tiers.separation
#print axioms Rainbow.Tiers.separation
#check Rainbow.Tiers.linear
#print axioms Rainbow.Tiers.linear

-- Rainbow.Gauge
#check Rainbow.Tiers.regular
#print axioms Rainbow.Tiers.regular
#check Rainbow.Tiers.Regular.log_bound
#print axioms Rainbow.Tiers.Regular.log_bound

-- Rainbow.Harmonic
#check Rainbow.log_increment
#print axioms Rainbow.log_increment
#check Rainbow.harmonic
#print axioms Rainbow.harmonic

-- Rainbow.Histogram
#check Rainbow.Tiers.histogram
#print axioms Rainbow.Tiers.histogram

-- Rainbow.Inside
#check Rainbow.Tiers.inside
#print axioms Rainbow.Tiers.inside

-- Rainbow.Ladder
#check Rainbow.Tiers.prescribe
#print axioms Rainbow.Tiers.prescribe
#check Rainbow.Tiers.ladder
#print axioms Rainbow.Tiers.ladder

-- Rainbow.Linear
#check Rainbow.Tiers.linear_lower
#print axioms Rainbow.Tiers.linear_lower
#check Rainbow.Tiers.linear_order
#print axioms Rainbow.Tiers.linear_order

-- Rainbow.LinearSizes
#check Rainbow.Tiers.linearSizes
#print axioms Rainbow.Tiers.linearSizes

-- Rainbow.Lower
#check Rainbow.Tiers.profile_error
#print axioms Rainbow.Tiers.profile_error
#check Rainbow.Tiers.obstruction
#print axioms Rainbow.Tiers.obstruction
#check Rainbow.Tiers.finite_lower
#print axioms Rainbow.Tiers.finite_lower
#check Rainbow.Tiers.lower
#print axioms Rainbow.Tiers.lower

-- Rainbow.LowerSizes
#check Rainbow.Tiers.lowerSizes
#print axioms Rainbow.Tiers.lowerSizes

-- Rainbow.Paint
#check Rainbow.Tiers.paint
#print axioms Rainbow.Tiers.paint

-- Rainbow.Price
#check Rainbow.Tiers.price
#print axioms Rainbow.Tiers.price

-- Rainbow.Realize
#check Rainbow.Realization.glue_sym
#print axioms Rainbow.Realization.glue_sym
#check Rainbow.Realization.glue_mass
#print axioms Rainbow.Realization.glue_mass
#check Rainbow.Realization.glue_cycle
#print axioms Rainbow.Realization.glue_cycle
#check Rainbow.Realization.on_set
#print axioms Rainbow.Realization.on_set
#check Rainbow.realize
#print axioms Rainbow.realize

-- Rainbow.Results
#check Rainbow.Tiers.classification
#print axioms Rainbow.Tiers.classification
#check Rainbow.Tiers.template_order
#print axioms Rainbow.Tiers.template_order
#check Rainbow.Tiers.relaxed_order
#print axioms Rainbow.Tiers.relaxed_order

-- Rainbow.Rows

-- Rainbow.Spectrum
#check Rainbow.Tiers.spectrum_card
#print axioms Rainbow.Tiers.spectrum_card
#check Rainbow.Tiers.mem_spectrum
#print axioms Rainbow.Tiers.mem_spectrum

-- Rainbow.Stack
#check Rainbow.Tiers.append
#print axioms Rainbow.Tiers.append
#check Rainbow.Tiers.stack
#print axioms Rainbow.Tiers.stack
#check Rainbow.Tiers.universal_plan
#print axioms Rainbow.Tiers.universal_plan

-- Rainbow.Star
#check Rainbow.Sparse.used
#print axioms Rainbow.Sparse.used
#check Rainbow.Sparse.room
#print axioms Rainbow.Sparse.room
#check Rainbow.fresh
#print axioms Rainbow.fresh
#check Rainbow.next_trail
#print axioms Rainbow.next_trail
#check Rainbow.Sparse.path
#print axioms Rainbow.Sparse.path
#check Rainbow.collision
#print axioms Rainbow.collision
#check Rainbow.Sparse.cycle
#print axioms Rainbow.Sparse.cycle
#check Rainbow.big_star
#print axioms Rainbow.big_star

-- Rainbow.Template

-- Rainbow.Trail
#check Rainbow.mem_vert
#print axioms Rainbow.mem_vert
#check Rainbow.mem_link
#print axioms Rainbow.mem_link
#check Rainbow.verts_le
#print axioms Rainbow.verts_le
#check Rainbow.links_le
#print axioms Rainbow.links_le
#check Rainbow.Trail.start
#print axioms Rainbow.Trail.start
#check Rainbow.snoc_old
#print axioms Rainbow.snoc_old
#check Rainbow.snoc_last
#print axioms Rainbow.snoc_last
#check Rainbow.add_inj
#print axioms Rainbow.add_inj
#check Rainbow.Trail.diff_snoc
#print axioms Rainbow.Trail.diff_snoc
#check Rainbow.Trail.step
#print axioms Rainbow.Trail.step
#check Rainbow.Trail.close
#print axioms Rainbow.Trail.close
#check Rainbow.verts_snoc
#print axioms Rainbow.verts_snoc
#check Rainbow.links_snoc
#print axioms Rainbow.links_snoc
#check Rainbow.Trail.clean
#print axioms Rainbow.Trail.clean
#check Rainbow.RingIn.mono
#print axioms Rainbow.RingIn.mono

-- Rainbow.Transfer
#check Rainbow.Tiers.copy_split
#print axioms Rainbow.Tiers.copy_split

-- Rainbow.Upper
#check Rainbow.Tiers.Rows.extend
#print axioms Rainbow.Tiers.Rows.extend
#check Rainbow.Tiers.extend
#print axioms Rainbow.Tiers.extend
#check Rainbow.Tiers.finite_upper
#print axioms Rainbow.Tiers.finite_upper
#check Rainbow.Tiers.upper
#print axioms Rainbow.Tiers.upper
#check Rainbow.Tiers.simultaneous
#print axioms Rainbow.Tiers.simultaneous

-- Rainbow.UpperCuts
#check Rainbow.Cuts.refund
#print axioms Rainbow.Cuts.refund
#check Rainbow.Cuts.spent
#print axioms Rainbow.Cuts.spent
#check Rainbow.Cuts.afford
#print axioms Rainbow.Cuts.afford
#check Rainbow.Cuts.splitCut
#print axioms Rainbow.Cuts.splitCut
#check Rainbow.Cuts.star
#print axioms Rainbow.Cuts.star
#check Rainbow.Cuts.pull
#print axioms Rainbow.Cuts.pull
#check Rainbow.Cuts.pullMany
#print axioms Rainbow.Cuts.pullMany
#check Rainbow.Cuts.base
#print axioms Rainbow.Cuts.base
#check Rainbow.Cuts.emptyReady
#print axioms Rainbow.Cuts.emptyReady
#check Rainbow.Cuts.manyZero
#print axioms Rainbow.Cuts.manyZero
#check Rainbow.Cuts.manyOne
#print axioms Rainbow.Cuts.manyOne
#check Rainbow.Cuts.stepEdges
#print axioms Rainbow.Cuts.stepEdges
#check Rainbow.Cuts.twice
#print axioms Rainbow.Cuts.twice
#check Rainbow.Cuts.cross
#print axioms Rainbow.Cuts.cross
#check Rainbow.Cuts.least
#print axioms Rainbow.Cuts.least
#check Rainbow.Cuts.clusters
#print axioms Rainbow.Cuts.clusters
#check Rainbow.Cuts.stars
#print axioms Rainbow.Cuts.stars

-- Rainbow.UpperGrowth
#check Rainbow.Cuts.grow
#print axioms Rainbow.Cuts.grow
#check Rainbow.Cuts.mass_le
#print axioms Rainbow.Cuts.mass_le
#check Rainbow.Cuts.total_le
#print axioms Rainbow.Cuts.total_le
#check Rainbow.Cuts.mass_spend
#print axioms Rainbow.Cuts.mass_spend
#check Rainbow.Cuts.stillLarge
#print axioms Rainbow.Cuts.stillLarge
#check Rainbow.Cuts.trim
#print axioms Rainbow.Cuts.trim
#check Rainbow.Cuts.reserve
#print axioms Rainbow.Cuts.reserve
#check Rainbow.Cuts.exactOrder
#print axioms Rainbow.Cuts.exactOrder
#check Rainbow.Cuts.extend
#print axioms Rainbow.Cuts.extend

-- Rainbow.UpperPlan

-- Rainbow.UpperPotential
#check Rainbow.Cuts.save
#print axioms Rainbow.Cuts.save
#check Rainbow.Cuts.progress
#print axioms Rainbow.Cuts.progress

-- Rainbow.UpperSizes
#check Rainbow.Tiers.upperSizes
#print axioms Rainbow.Tiers.upperSizes

-- Rainbow.UpperSplit
#check Rainbow.Cuts.splitSize
#print axioms Rainbow.Cuts.splitSize

#print Rainbow.Tiers.Property
#print Rainbow.Cuts.mergePool
#print Rainbow.Cuts.Absorbs
#print Rainbow.pairs
#print Rainbow.mass
#print Rainbow.nbr
#print Rainbow.palette
#print Rainbow.Caps
#print Rainbow.RingIn
#print Rainbow.core
#print Rainbow.cutOff
#print Rainbow.bound
#print Rainbow.packets
#print Rainbow.Tiers.UniversalPayments
#print Rainbow.Tiers.Cover
#print Rainbow.Tiers.band
#print Rainbow.Tiers.rect
#print Rainbow.Tiers.Relaxed
#print Rainbow.Tiers.gauge
#print Rainbow.Tiers.scale
#print Rainbow.Tiers.Regular
#print Rainbow.Tiers.AtOrder
#print Rainbow.Tiers.allowance
#print Rainbow.Tiers.Near
#print Rainbow.Realization.glue
#print Rainbow.Tiers.Starting
#print Rainbow.Tiers.Between
#print Rainbow.Tiers.Rows
#print Rainbow.Tiers.sumTree
#print Rainbow.Tiers.spectrum
#print Rainbow.Sparse
#print Rainbow.choices
#print Rainbow.Tiers.Template
#print Rainbow.Tiers.Exact
#print Rainbow.Tiers.Universal
#print Rainbow.verts
#print Rainbow.links
#print Rainbow.Trail
#print Rainbow.snoc
#print Rainbow.Tiers.Copy
#print Rainbow.Tiers.HasCycle
#print Rainbow.Tiers.Split
#print Rainbow.Cuts.add
#print Rainbow.Cuts.many
#print Rainbow.Cuts.emptyPool
#print Rainbow.Cuts.ready
#print Rainbow.Cuts.spend
#print Rainbow.Cuts.mass
#print Rainbow.Plan
#print Rainbow.Tiers.interval_cost
#print Rainbow.Tiers.volume
#print Rainbow.Tiers.widths
#print Rainbow.Tiers.exact_cost
#print Rainbow.Tiers.separation
#print Rainbow.Tiers.linear
#print Rainbow.Tiers.histogram
#print Rainbow.Tiers.linear_lower
#print Rainbow.Tiers.linear_order
#print Rainbow.Tiers.profile_error
#print Rainbow.Tiers.obstruction
#print Rainbow.Tiers.finite_lower
#print Rainbow.Tiers.lower
#print Rainbow.Tiers.lowerSizes
#print Rainbow.Tiers.price
#print Rainbow.Tiers.classification
#print Rainbow.Tiers.template_order
#print Rainbow.Tiers.relaxed_order
#print Rainbow.Tiers.stack
#print Rainbow.Tiers.universal_plan
#print Rainbow.Tiers.copy_split
#print Rainbow.Tiers.finite_upper
#print Rainbow.Tiers.simultaneous
#print Rainbow.Tiers.upperSizes

run_cmd do
  let env ← getEnv
  let mut decls : Std.HashSet Name := {}
  for moduleName in env.header.moduleNames, info in env.header.moduleData do
    if (`Rainbow).isPrefixOf moduleName then
      for id in info.constNames do decls := decls.insert id
  if decls.isEmpty then throwError "Empty library"
  let action : CollectAxioms.M Unit := decls.toArray.forM CollectAxioms.collect
  let (_, state) := (action.run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unapproved axiom {ax}"
  logInfo m!"PASS transitive axiom audit for {decls.size} declarations, union {state.axioms}"

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStream

/-! # Exact normalized thermal equation on every time interval -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial
open Fields MeasureTheory Set Filter Topology Metric Column Sample FieldData
open GraphMetric GraphMetric.Cuts GraphMetric.Cuts.PhaseMoment Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime V)
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Linked

variable {u : Slot} {i : Fin 6} {W : Set Space} {b : Calibrated} {P : Parameters}
    {m q : Fin 6 → ℝ} {rate : Fin 6 → ℝ → ℝ} {L t : ℝ}
    {g : Fin 6 → Spacetime → Space → ℝ} {U : MaxwellGroup.State} {H : Space → Space}
    {J : ℝ → MaxwellGroup.State} {w : ℝ → Space → Cell}
    (e : Linked u i W b P m q rate L g U H J w) {a h : Space → ℝ}

include e

theorem through {G : Total} (r : Slices b P m q rate L g G U H J w)
    (ht : t ∈ Icc (0:ℝ) 10) (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a)
    (wa : tsupport a ⊆ W) (ch : ContDiff ℝ ∞ h) :
    PhaseMoment.tested u.R (Cuts.part u.f h) (scalar a) t =
    initialMoment (select u.R i a h) G +
      ∫ s in (0:ℝ)..t, PhaseMoment.tested u.R (Cuts.forcing u.f u.S u.A u.Ω h) (scalar a) s +
        PhaseMoment.tested u.R (Cuts.transport u.f u.V h) (fderiv ℝ a) s := by
  obtain ⟨c,d⟩ := select_test u.R i ca ka ch
  have cp := r t ht _ c d
  have ca' : Continuous (scalar a) := ca.continuous.smul continuous_const
  have ka' : HasCompactSupport (scalar a) := ka.smul_right
  have dc := ca.continuous_fderiv (by simp)
  have ii := pair_time (u.birth ch) ca' ka' ht
  have jj := pair_time (u.spin ch) ca' ka' ht
  have kk := pair_time (u.drift ch) ca' ka' ht
  have ll := pair_time (u.flows ch) dc (ka.fderiv ℝ) ht
  rw [kineticRHS,e.reaction ht a ch,e.spin_limit ht ca ka ch,e.flow ht ca ka wa ch,
    ← intervalIntegral.integral_add ii jj,← intervalIntegral.integral_add kk ll,add_assoc,
    ← intervalIntegral.integral_add (ii.add jj) (kk.add ll)] at cp
  refine Eq.trans ?_ (cp.trans ?_)
  · rw [(u.parts ch).test ca' ka']
    exact integral_congr_ae (ae_of_all _ fun x =>
      (moment_one (a:=a) ht x ((u.parts ch).slice t x) (e.density t x)).symm)
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  have i₁ := (pair_int (u.birth ch) ca' ka' s).1
  have i₂ := (pair_int (u.spin ch) ca' ka' s).1
  have i₃ := (pair_int (u.drift ch) ca' ka' s).1
  dsimp only
  rw [(u.forces ch).test ca' ka',(u.flows ch).test dc (ka.fderiv ℝ),← add_assoc,
    ← integral_add i₁ i₂,← integral_add (f := fun x => pair u.R (Cuts.part u.S h) (scalar a) (s,x) + pair u.R (u.scatter h) (scalar a) (s,x)) (i₁.add i₂) i₃]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  simp [u.sum ch,pair,add_comm,add_left_comm]

theorem equation {G : Total} (r : Slices b P m q rate L g G U H J w)
    (h : Space → ℝ) (ch : ContDiff ℝ ∞ h) :
    Equation W u.R (Cuts.part u.f h) (Cuts.forcing u.f u.S u.A u.Ω h)
      (Cuts.transport u.f u.V h) := by
  intro a ca ka wa s hs t ht
  have ca' : Continuous (scalar a) := ca.continuous.smul continuous_const
  have ka' : HasCompactSupport (scalar a) := ka.smul_right
  have dc := ca.continuous_fderiv (by simp)
  rw [e.through r ht ca ka wa ch,e.through r hs ca ka wa ch,add_sub_add_left_eq_sub]
  simp_rw [(u.forces ch).test ca' ka',(u.flows ch).test dc (ka.fderiv ℝ)]
  have int (v : ℝ) (hv : v ∈ Icc (0:ℝ) 10) :=
    (pair_time (u.forces ch) ca' ka' hv).add (pair_time (u.flows ch) dc (ka.fderiv ℝ) hv)
  exact sub_eq_iff_eq_add.mpr ((intervalIntegral.integral_add_adjacent_intervals
    (int s hs) ((int s hs).symm.trans (int t ht))).symm.trans (add_comm _ _))

end Linked

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial

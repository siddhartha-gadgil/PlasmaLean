/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnEndpointBalance

/-! # The weak kinetic equation on the entire prescribed pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace Column

variable {T e L C D : ℝ} {P : Parameters} {d : Calibrated} {ν : Fin 6 → Space → ℝ}
    {E B : ℝ × ℝ → Space} {u₀ : ℝ → Cell} {g : Fin 6 → ℝ × ℝ → Space → ℝ}

/-- Every finite probe of the supported input has a common bound over
the whole pulse. The probe need only be continuous on each species. -/
theorem probe_bound (P : Parameters) (C L : ℝ) {f : Species.Momentum → ℝ}
    (c : Continuous f) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ u, Kinetic.Packed P C L u → ‖integralTest f u‖ ≤ N := by
  obtain ⟨A,j⟩ := (CapLocal.slab_compact L).exists_bound_of_continuousOn c.continuousOn
  exact ⟨|Species.μ.real (allSlots L) * (C*A)|,abs_nonneg _,fun _ h =>
    (integralTest_bound h.box h.support j).trans (le_abs_self _)⟩

/-- The full-time balance follows from arbitrarily late positive prefixes,
the phase and fuel box, and essential boundedness of the fields. This
needs no additional terminal trace and no regularity of the initial data. -/
theorem kinetic_endpoint (pt : 0 < T)
    (law : ∀ t ∈ Ioo 0 T, Kinetic.Tested t e L d P ν E B u₀ g)
    (b : Kinetic.Bounds T C L P u₀ g)
    (bd : ∀ᵐ z ∂Planar.slab T, ‖E z‖ ≤ D ∧ ‖B z‖ ≤ D)
    (rate : ∀ i, ∃ M, AngleTest.Rate (L+1) M (ν i)) :
    Kinetic.Tested T e L d P ν E B u₀ g := by
  intro f hf φ a b' c k endp
  have pc : 0 ≤ C := le_trans ((b.phase 0).2 0 0).1 ((b.phase 0).2 0 0).2
  have q : Continuous f := continuous_prod_of_discrete_left.mpr fun i => (hf i).1.continuous
  obtain ⟨A,pa,h⟩ := probe_bound P C L q
  obtain ⟨V,pv,j⟩ := probe_bound P C L
    (((PiLp.continuous_apply 2 _ 2).comp Kinetic.velocity_cont).mul q)
  obtain ⟨W,pw,m⟩ := action_probe_bound e D P C pc hf rate
  obtain ⟨Q,pq,n⟩ := source_probe_bound d P C L pc hf
  refine Endpoint.balance (H:=A+V+W+Q)
    (u:=fun z => integralTest f (cellsOf L g z))
    (v:=fun z => integralTest (fun y => Kinetic.velocity y 2 * f y) (cellsOf L g z))
    (w:=fun z => integralTest (Kinetic.action e (E z) (B z) ν f) (cellsOf L g z))
    (r:=fun z => Kinetic.sourceMoment d P f (cellsOf L g z))
    (j:=fun x => integralTest f (u₀ x)) pt (by positivity) ?_
    (fun t ht => law t ht f hf) c k endp
  filter_upwards [b.packed,bd] with z i v
  exact ⟨(h _ i).trans (by linarith),(j _ i).trans (by linarith),
    (m _ i _ _ v.1 v.2).trans (by linarith),(n _ i).trans (by linarith)⟩

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild

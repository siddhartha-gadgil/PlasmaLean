/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPricePolar

/-! # A common spatial collar for all directional caps -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Sensor
open Real Forms Contract

namespace Collar
open Design.RationalStellarator Newton
open scoped Manifold

variable {R z S w : ℝ → ℝ → ℝ} {K : Plane → Space} {P : Plane → ℝ}
variable {Ω : Set Space} {G Y : Space → Space} {a b c r s κ ξ η : ℝ}

def Cuts (K : Plane → Space) (G : Space → Space) (W : Set Space) (e : Space) : Prop :=
  ∃ a : ℝ, (∃ q, a < ⟪e,K q⟫) ∧ ∃ f : Space → ℝ,
    ∀ y ∈ W, a < ⟪e,y⟫ → HasFDerivAt f (innerSL ℝ (G y)) y

theorem Cuts.sub {W U : Set Space} {e : Space} (i : U ⊆ W) (h : Cuts K G W e) :
    Cuts K G U e := by
  obtain ⟨a,b,f,d⟩ := h
  exact ⟨a,b,f,fun y m => d y (i m)⟩

theorem local_cuts (k : EmbeddedTorus R z) (h : VacuumField Ω G)
    (s : range (Forms.torusMap R z) ⊆ Ω) (p : Periodic P)
    {q : Plane} {e : Space} (a₀ : a < ⟪e,Forms.torusMap R z q⟫)
    (d : ∀ y, a < ⟪e,Forms.torusMap R z y⟫ → LocalGauge (Forms.torusMap R z) G P y) :
    ∃ U ∈ 𝓝 e, ∃ W : Set Space, IsOpen W ∧ range (Forms.torusMap R z) ⊆ W ∧
      ∀ v ∈ U, Cuts (Forms.torusMap R z) G W v := by
  let K := Forms.torusMap R z
  obtain ⟨m,l,i⟩ := exists_between a₀
  let A := {q | a < ⟪e,K q⟫}
  have g : IsOpen A := isOpen_lt continuous_const
    (continuous_const.inner k.contDiff_torusMap.continuous)
  obtain ⟨f,u⟩ := atlas k h s p A (fun y j =>
    (eventually_mem_set.mpr (g.mem_nhds j)).mono d)
  let B := interior {y | HasFDerivAt f (innerSL ℝ (G y)) y}
  let V := {t : Space × Space | ⟪t.1,t.2⟫ < m} ∪ (Prod.snd ⁻¹' B)
  have o : IsOpen V := (isOpen_lt (continuous_fst.inner continuous_snd) continuous_const).union
    (isOpen_interior.preimage continuous_snd)
  have r : ({e} : Set Space) ×ˢ range K ⊆ V := by
    rintro ⟨v,y⟩ ⟨ve,p,eq⟩
    change v = e at ve
    subst v
    change K p = y at eq
    subst y
    rcases lt_or_ge ⟪e,K p⟫ m with b|b
    · exact Or.inl b
    exact Or.inr (mem_interior_iff_mem_nhds.mpr (u p (l.trans_le b)))
  obtain ⟨U,W,op,t,o₁,o₂,j⟩ := generalized_tube_lemma isCompact_singleton
    k.periodicTorus.isCompact_range_torusMap o r
  have x : Continuous (fun v : Space => ⟪v,K q⟫) := continuous_id.inner continuous_const
  have y : {v | m < ⟪v,K q⟫} ∈ 𝓝 e := x.continuousAt.preimage_mem_nhds (lt_mem_nhds i)
  refine ⟨_,inter_mem (op.mem_nhds (o₁ rfl)) y,W,t,o₂,?_⟩
  intro v b
  refine ⟨m,⟨q,b.2⟩,f,?_⟩
  intro z n l
  exact interior_subset ((j (show (v,z) ∈ U ×ˢ W from ⟨b.1,n⟩)).resolve_left
    (not_lt.mpr l.le))

theorem compact_cuts
    (a : ∀ e : Space, ‖e‖ = 1 → ∃ U ∈ 𝓝 e, ∃ W : Set Space, IsOpen W ∧
      range K ⊆ W ∧ ∀ v ∈ U, Cuts K G W v) :
    ∃ W : Set Space, IsOpen W ∧ range K ⊆ W ∧ ∀ e : Space, ‖e‖ = 1 → Cuts K G W e := by
  let P := fun D : Set Space => ∃ W, IsOpen W ∧ range K ⊆ W ∧ ∀ v ∈ D, Cuts K G W v
  have b : P (sphere (0:Space) 1) := by
    apply (isCompact_sphere (0:Space) 1).induction_on (p:=P)
    · exact ⟨univ,isOpen_univ,subset_univ _,fun _ h => h.elim⟩
    · rintro U V i ⟨W,g,l,f⟩
      exact ⟨W,g,l,fun _ p => f _ (i p)⟩
    · rintro U V ⟨W,g,l,f⟩ ⟨A,h,m,j⟩
      refine ⟨W ∩ A,g.inter h,subset_inter l m,?_⟩
      rintro e (i|i)
      · exact Cuts.sub inter_subset_left (f e i)
      exact Cuts.sub inter_subset_right (j e i)
    · intro x i
      obtain ⟨U,l,f⟩ := a x (by simpa using i)
      exact ⟨U,mem_nhdsWithin_of_mem_nhds l,f⟩
  simpa [P] using b

end Collar

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

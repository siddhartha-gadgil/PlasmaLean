/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutInventoryReadout

/-! # Finite-pulse performance from measurements on the dilated wall device -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace Cuts

open Burn.Operating Bath.Burn Bath.Burn.Retain
variable {A O W B E : Set Space} {c C M L : ℝ} {U : ℝ → Set Space}

/-- A transfer statement on *given* cuts. In addition to the exact conservation
and plant data, the hypotheses only involve densities, moments and readouts. -/
def Transfers (n : Nested A O E B U) (bad : Set Space) (M L : ℝ) : Prop :=
  ∀ {T : ℝ} {hT : T ∈ Icc 15 15.01} {x : Retain.Layer T hT 0.01}
    {y : Retain.Layer T hT 0.009} {m h},
  ProfileData x y M A O E bad m → ProfileReadout h U L m →
  InventoryData x y M A O E bad U h →
  SpatialLedger n.geometry (occupied O E) h →
  FinitePulsePerformance (spatialTarget n.geometry) h

theorem eventual_measured (a : Regular A) (o : Regular O) (pa : 0 < volume.real A)
    (ma : volume.real A < volume.real O) (pc : 0 < c) (pm : 20 ≤ M) :
    ∀ᶠ L : ℝ in atTop, ∀ E U, ∀ n : Observes A O W B c C L E U,
    ∀ bad, MeasurableSet bad → volume bad ≠ ⊤ → volume.real bad ≤ M*L^2 →
      Disjoint (Dilation.back L ⁻¹' B) bad → Transfers n.cuts bad M L := by
  have pe : 0 < 0.0003*Fusion.keV := by norm_num [Fusion.keV]
  filter_upwards [eventual_profiles (W := W) (B := B) (C := C) a o pa ma pc pm,
    eventual_small_layer (W := W) (B := B) (c := c) (C := C) a o pa
      (M := M) (by linarith only [pm]) pe] with L pro small
  intro E U n bad mb fin size away T hT x y m h data read inv ledger
  have p := pro E U n fin size data read
  exact Retain.spatial_transfer ledger (inventory_errors n.cuts (small E U n bad fin size away) mb p inv)

/-- The radius bound covers signal travel and the diameter of a measuring cell.
The uniform bound on measured densities may be increased after fixing this radius. -/
def PerformanceFamily (A O W : Set Space) (R : ℝ) : Prop :=
  ∃ B, Regular B ∧ closure B ⊆ A ∧ ∃ c C M₀ : ℝ, 0 < c ∧ c < C ∧ 20 ≤ M₀ ∧
    ∀ M : ℝ, M₀ ≤ M → ∀ᶠ L : ℝ in atTop, ∃ E U bad,
      ∃ n : Observes A O W B c C L E U, Tube A O B R M L bad ∧ Transfers n.cuts bad M L

theorem performance_family (a : Regular A) (o : Regular O)
    (ao : A ⊆ O) (pa : 0 < volume.real A) (ma : volume.real A < volume.real O)
    (w : IsOpen W) (sub : closure O ⊆ W) {R : ℝ} (pr : 0 < R) :
    PerformanceFamily A O W R := by
  obtain ⟨B,b,ba,c,C,pc,cc,obs⟩ := observations a o ao pa ma w sub
  obtain ⟨D,_,tube⟩ := common_tube a o b ba ao pr
  refine ⟨B,b,ba,c,C,max 20 D,pc,cc,le_max_left _ _,?_⟩
  intro M pm
  obtain ⟨pm,pd⟩ := max_le_iff.mp pm
  filter_upwards [obs,tube,eventual_measured (W := W) (B := B) (C := C)
    a o pa ma pc pm] with L op u m
  obtain ⟨E,U,n⟩ := op
  obtain ⟨bad,t⟩ := u
  have size := t.size.trans (mul_le_mul_of_nonneg_right pd (sq_nonneg L))
  exact ⟨E,U,bad,n,{t with size := size},
    m E U n bad t.measurable t.finite size t.separated.symm⟩

theorem wall_performance {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {K W U V D : Set Space} {l μ p q C b : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space} {v : TraceVacuum l j A B G F}
    (data : WallData v H μ p q b i o U V D W Ψ C) {R : ℝ} (pr : 0 < R) :
    PerformanceFamily (core v.R v.z) (core v.S v.w) W R := by
  obtain ⟨g,h⟩ := matching_geometry v.dom.oi v.dom.oo v.dom.co v.nested
    ⟨_,data.pressure.2.1⟩ (fun e => v.dom.co.ne_univ (by rw [e,closure_univ]))
  have p := g.pos
  have a := g.inner
  have b := g.outer
  rw [h.total] at p
  rw [h.fraction] at a b
  exact performance_family (regular_core v.dom.inner v.dom.ci) (regular_core v.dom.outer v.dom.co)
    v.dom.nested (by simpa using (lt_div_iff₀ p).mp a) ((div_lt_one p).mp b) data.wall.op data.gap pr

end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

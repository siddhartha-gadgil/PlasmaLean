/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupJump

/-! # Sharp jump-independent bounds by a least majorant -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability

namespace Supremum

open Rel.Kernel Rel.Kernel.Local

variable {x₀ : Total} {T ρ P M N R J δ l B : ℝ}
    {G : ℝ → Cell → Cell} {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {D H : Flight.Field} {a : Mild.Source q T ρ M N P G}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {χ : Pulse.Weight} {Y : Pulse.Exterior.Profile} {V : ℝ → Cell}
    {b : Space} {t : ℝ} {f g : ℝ → Total}


theorem Bound.mono {A : ℝ} (p : Bound b J T l A f) (w : A ≤ B) : Bound b J T l B f :=
  fun t ht => (p t ht).mono (mul_le_mul_of_nonneg_right w (Real.exp_pos _).le)

theorem least {A : ℝ} (p : Bound b J T l A f) (B : ℝ) :
    ∃ U, B ≤ U ∧ Bound b J T l U f ∧
      ∀ V, B ≤ V → Bound b J T l V f → U ≤ V := by
  let S := {U : ℝ | B ≤ U ∧ Bound b J T l U f}
  have w : S.Nonempty := ⟨max B A,le_max_left ..,p.mono (le_max_right ..)⟩
  have d : BddBelow S := ⟨B,fun _ h => h.1⟩
  obtain ⟨u,_,t,j⟩ := exists_seq_tendsto_sInf w d
  refine ⟨sInf S,le_csInf w (fun _ h => h.1),?_,fun V k h => csInf_le d ⟨k,h⟩⟩
  intro s hs
  have y : ∀ᵐ z ∂ν, ∀ n : ℕ, z.1 ∈ ball b (J-s) → |f s z| ≤ u n*Real.exp (l*s) :=
    ae_all_iff.mpr fun n => (j n).2 s hs
  filter_upwards [y] with z hy hz
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds (t.mul_const _) (fun n => hy n hz)

/-- The decay rate need only dominate the local source coefficient.
It is independent of the grid size of the angular operator. -/
theorem bootstrap {A K C : ℝ}
    (pd : 0 < δ)
    (c : Continuous f) (m₀ : Continuous g)
    (y : ∀ t ∈ Ioo (0:ℝ) T,
      HasDerivAt (fun s => Species.transport m q pm D H 1 s 0 (f s))
        (Species.transport m q pm D H 1 t 0 (g t+(multi h δ).generator 1 δ (f t))) t)
    (j : LocalBound (ball b J) B (f 0))
    (k : ∀ U, B ≤ U → Bound b J T l U f → ∀ t ∈ Ioo (0:ℝ) T,
      LocalBound (ball b (J-t)) ((K*U+C)*Real.exp (l*t)) (g t))
    (prior : Bound b J T l A f) (pl : 0 ≤ l)
    (w : K < l) (v : K*B+C ≤ l*B) : Bound b J T l B f := by
  obtain ⟨U,e,d,h⟩ := least prior B
  suffices U ≤ B from d.mono this
  by_contra! g
  let R := K*U+C+δ⁻¹*U
  have p : 0 < δ⁻¹+l := add_pos_of_pos_of_nonneg (inv_pos.mpr pd) pl
  have a : R/(δ⁻¹+l) < U := by
    rw [div_lt_iff₀ p]
    dsimp [R]
    linarith only [v,mul_pos (sub_pos.mpr w) (sub_pos.mpr g)]
  let D' := max B (R/(δ⁻¹+l))
  have z : B ≤ D' := le_max_left ..
  apply (max_lt g a).not_ge
  apply h D' z
  apply improve pd c m₀ y (j.mono z) (k U e d) d
  rw [mul_comm (δ⁻¹+l)]
  exact (div_le_iff₀ p).mp (le_max_right B (R/(δ⁻¹+l)))

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

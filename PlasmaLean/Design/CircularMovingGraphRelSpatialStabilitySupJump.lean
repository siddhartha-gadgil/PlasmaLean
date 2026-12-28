/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupFlight

/-! # Removing the stiff angular loss in local phase comparison -/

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


theorem LocalBound.mix {Z : Set Space} {x : Total}
    (w : LocalBound Z B x) (Y : RelJump.Law Species.μ) :
    LocalBound Z B (Y.mix 1 x) := by
  have k (i) := (Y.mp i).quasiMeasurePreserving.ae w
  filter_upwards [Y.mix_ae 1 x,ae_all_iff.mpr k] with z e j hz
  rw [e,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 6)).mpr
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => j i hz)).trans_eq ?_
  simp [Fintype.card_prod,mul_comm]

def Bound (b : Space) (J T l B : ℝ) (f : ℝ → Total) :=
  ∀ t ∈ Icc (0:ℝ) T, LocalBound (ball b (J-t)) (B*Real.exp (l*t)) (f t)

/-- Recover the full weighted bound from its initial value and
the weighted source including the jump gain. The loss shift cancels
the matching part of the angular gain. -/
theorem improve {U R : ℝ}
    (pd : 0 < δ)
    (c : Continuous f) (m₀ : Continuous g)
    (y : ∀ t ∈ Ioo (0:ℝ) T,
      HasDerivAt (fun s => Species.transport m q pm D H 1 s 0 (f s))
        (Species.transport m q pm D H 1 t 0 (g t+(multi h δ).generator 1 δ (f t))) t)
    (j : LocalBound (ball b J) B (f 0))
    (k : ∀ t ∈ Ioo (0:ℝ) T, LocalBound (ball b (J-t)) (R*Real.exp (l*t)) (g t))
    (prior : Bound b J T l U f) (w : R+δ⁻¹*U ≤ (δ⁻¹+l)*B) :
    Bound b J T l B f := by
  let Z := fun t => g t + δ⁻¹ • (multi h δ).mix 1 (f t)
  have cz : Continuous Z := m₀.add (((multi h δ).mix 1).continuous.comp c |>.const_smul δ⁻¹)
  intro t ht
  have eq (s : ℝ) :
      g s+(multi h δ).generator 1 δ (f s) = Z s - δ⁻¹ • f s := by
    change g s + δ⁻¹ • ((multi h δ).mix 1 (f s) - f s) =
      g s + δ⁻¹ • (multi h δ).mix 1 (f s) - δ⁻¹ • f s
    rw [smul_sub]
    abel
  refine flight_compare (m:=m) (q:=q) (ρ:=δ⁻¹) (pm:=pm) (D:=D) (H:=H) c cz ht.1 ?_ j ?_
  · intro s hs
    have a := y s ⟨hs.1,hs.2.trans_le ht.2⟩
    rw [eq] at a
    exact a
  intro s hs
  have a : s ∈ Ioo 0 T := ⟨hs.1,hs.2.trans_le ht.2⟩
  have z := prior _ (Ioo_subset_Icc_self a)
  refine ((k s a).add ((z.mix (multi h δ)).smul (inv_pos.mpr pd).le)).mono ?_
  linarith only [mul_le_mul_of_nonneg_right w (Real.exp_pos (l*s)).le]

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

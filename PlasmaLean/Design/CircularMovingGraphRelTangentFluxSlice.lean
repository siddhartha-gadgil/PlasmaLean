/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTangentFluxFibre

/-! # The sharp slab inequality at one physical time -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval ContDiff
namespace Conduction.Transit.Flux
open Rel.Average Rel.Kernel.Local.Reaction Pulse RelJump

variable {h b R z t T L e a : ℝ} {p x u : Space}


variable {angle : Fin 6 → ℝ → ℝ} {δ M C K J : ℝ}
    {c : Space} {f : Total} {D H : Flight.Field} {φ : Weight}

def actionCost (R L M C K J e : ℝ) :=
  cellCap L M * (area (R+1) * baseError C K e + fieldError C e * (area (R+1)+J))

theorem error_integral (z : ℝ) (ph : 0 < h) (h₁ : h ≤ 1)
    (pc : 0 ≤ C) (pk : 0 ≤ K) (pm : 0 ≤ M) (e L : ℝ) (bd : energy D H t c R ≤ J) :
    let g := (patch (R+1) z (2*h)).indicator
      (fun x => cellCap L M * localError C K e D H t (x+c))
    Integrable g ∧ (∫ x, g x) ≤ actionCost R L M C K J e * √h := by
  intro g
  let U := patch (R+1) z (2*h)
  have v : IntegrableOn (fun _ => baseError C K e) U :=
    integrableOn_const (patch_compact ..).measure_ne_top
  have w := ((size_int D H (R+1) z (2*h) t c).const_mul (fieldError C e))
  have i : IntegrableOn (fun x => localError C K e D H t (x+c)) U := v.add w
  refine ⟨(integrable_indicator_iff (patch_meas ..)).mpr (i.const_mul _),?_⟩
  unfold g localError actionCost
  rw [integral_indicator (patch_meas ..),integral_const_mul,integral_add v w,setIntegral_const,
    smul_eq_mul,integral_const_mul,mul_assoc (cellCap L M)]
  apply mul_le_mul_of_nonneg_left _ (cellCap_pos L pm)
  exact (add_le_add
    (mul_le_mul_of_nonneg_right (thin_volume _ _ ph.le h₁) (baseError_pos pc pk e))
    (mul_le_mul_of_nonneg_left (size_bound z ph bd) (fieldError_pos pc e))).trans_eq (by ring)

/-- Uniform in the thin width b and in the angular jump parameter.
The time integral of the two signed terms on the right is fixed by
the regularized equation and the reaction source. -/
theorem slice_bound (pr : 0 < R) (pb : 0 < b) (bh : b ≤ h) (h₁ : h ≤ 1) (pa : 0 < a)
    (m : ∀ i, Measurable (angle i)) (pδ : 0 < δ) (g : GateBound e a L angle C)
    (pk : 0 ≤ K) (d : ∀ x, ‖fderiv ℝ (cap pr) x‖ ≤ K) (ht : t ∈ Icc (0:ℝ) 10)
    (pm : 0 ≤ M) (u : Box M f) (off : Supported L f) (bd : energy D H t c R ≤ J) (z : ℝ) :
    let φ := Sample.offsetTest c (probe pr z b h L e a)
    b⁻¹ * absolute e L (patch R z b) c f ≤
      (Pulse.moment φ t ((multi m δ).generator 1 δ f) +
        Pulse.moment (stream masses (charges e) D H φ) t f) +
      (2/h * |e|) * stock L (patch (R+1) z h) c f +
      (actionCost R L M C K J e * √h + area R * glance e L M * a) := by
  intro φ
  have ph := pb.trans_le bh
  have reg : Test φ := Sample.offset_test _ (probe_regular pr).1
  have sm : ∀ i, ContDiff ℝ 1 (φ i) := Sample.offset_smooth _ (probe_regular pr).2
  obtain ⟨i,eq⟩ := acted_int reg sm m δ e D H t f
  obtain ⟨j,v⟩ := split_phase i c
  obtain ⟨w,l⟩ := error_integral z ph h₁ g.pos pk pm e L bd
  have r := (norm_integral_le_of_norm_le w (error_at pr pb bh m pδ g d ht u off D H c z)).trans l
  rw [integral_sub j (main_int ..),v,eq,Real.norm_eq_abs] at r
  have b₀ := (neg_le_abs _).trans r
  rw [mul_assoc (2/h)]
  linarith only [compare_boxes pr pb ph pa e pm u off z c,b₀]

end Conduction.Transit.Flux
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

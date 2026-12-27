/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnCellSurvival
public import PlasmaLean.Design.CircularMovingGraphRelKernelSmooth
public import PlasmaLean.Design.CircularMovingGraphRelColumnThermal

/-! # The cut Gaussian fuel packets along the depletion trajectory -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species
open scoped NNReal ENNReal
open Rel.Kernel Rel.Kernel.Local

open PlasmaLean.Circular.Construction.Flow.Persist.Burn
namespace Column

/-- Change the momentum unit by a positive scalar. -/
def PacketPath.expand {T r : ℝ} {μ : ℝ → Measure Space} (p : PacketPath T μ)
    (hr : 0 < r) : PacketPath T (fun t => (μ t).map (fun x => r • x)) where
  f t x := p.f t (r⁻¹ • x) / r ^ Module.finrank ℝ Space
  smooth := by
    have h : ContDiff ℝ 1 (fun z : ℝ × Space => (z.1,r⁻¹ • z.2)) := by fun_prop
    exact (p.smooth.comp h).div_const (r ^ Module.finrank ℝ Space)
  compact := by
    apply HasCompactSupport.intro (p.compact.image
      (show Continuous (fun z : ℝ × Space => (z.1,r • z.2)) by fun_prop))
    rintro ⟨t,x⟩ h
    change p.f t (r⁻¹ • x) / _ = 0
    have e : p.f t (r⁻¹ • x) = 0 :=
      Classical.byContradiction fun ne => h ⟨(t,r⁻¹ • x),subset_tsupport _ ne,
        Prod.ext rfl (smul_inv_smul₀ hr.ne' x)⟩
    rw [e,zero_div]
  radial t x y h := by
    rw [p.radial t (r⁻¹ • x) (r⁻¹ • y) (by rw [norm_smul,norm_smul,h])]
  nonneg t h x := div_nonneg (p.nonneg t h _) (by positivity)
  eval _ h := ((p.packet h).expand r hr).eval

namespace Fuel

variable {θ q : ℝ} {k : Space × Space → ℝ} {u v : ℝ → Space → ℝ}
    (ht : θ ∈ Icc 15 15.01)

theorem packet_smooth : ContDiff ℝ 1 (Species.Packet.fuel ht).f := by
  have s : ContDiff ℝ 1 (energyAt θ) := contDiff_const.mul (contDiff_id.norm_sq ℝ)
  have g : ContDiff ℝ 1 (gasMax 1) :=
    (contDiff_const.mul (contDiff_id.norm_sq ℝ)).exp.div_const _
  exact (g.mul ((((window_smooth.of_le (by simp)).comp s).mul contDiff_const))).div_const _

theorem packet_radial {x y : Space} (h : ‖x‖ = ‖y‖) :
    (Species.Packet.fuel ht).f x = (Species.Packet.fuel ht).f y := by
  let f (x : Space) := gasMax 1 x * (window (energyAt θ x) * (1/2)) / (window_filter.cut ht).mass
  change f x = f y
  unfold f gasMax energyAt
  rw [h]

theorem packet_eval {w : Space → ℝ} (mw : Measurable w) (pw : ∀ x, 0 ≤ w x)
    {g : Space → ℝ} (mg : Measurable g) :
    (∫ x, (Species.Packet.fuel ht).f x * w x * g x) = ∫ x, g x ∂Rel.Kernel.survivors ht w := by
  have id := (Species.Packet.fuel ht).eval (fun x => w x * g x) (mw.mul mg)
  unfold Rel.Kernel.survivors at id ⊢
  rw [integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at id
  simp_rw [mul_assoc]
  rw [id,integral_withDensity_eq_integral_toReal_smul
    (mw.div_const 2).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2),
    ENNReal.toReal_ofReal (div_nonneg (pw x) (by norm_num : (0:ℝ) ≤ 2)),smul_eq_mul]
  ring

theorem fraction_radial
    (rk : ∀ e : Space ≃ₗᵢ[ℝ] Space, ∀ x y, k (e x,e y) = k (x,y))
    (rv : ∀ s ∈ Icc (0:ℝ) 10, ∀ e : Space ≃ₗᵢ[ℝ] Space, ∀ x, v s (e x) = v s x)
    (t : ℝ) {x y : Space} (h : ‖x‖ = ‖y‖) :
    fraction (law ht) q k v t x = fraction (law ht) q k v t y := by
  let e := (ℝ ∙ (x-y))ᗮ.reflection
  have a : e x = y := Submodule.reflection_sub h
  have id (s : ℝ) : rate (law ht) k (v ∘ clock) x s =
      rate (law ht) k (v ∘ clock) (e x) s := by
    have i := (law_rotate e ht).integral_comp e.toHomeomorph.measurableEmbedding
      (fun p => v (clock s) p • k (e x,p))
    simp only [rv _ (clock_mem s) e,rk] at i
    exact i
  simp_rw [fraction,id,a]

end Fuel

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild

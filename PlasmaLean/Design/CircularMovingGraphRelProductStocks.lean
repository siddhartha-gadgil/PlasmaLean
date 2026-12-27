/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelProductSample


/-! # Exact weak moments of the product momentum distributions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {θ c q t : ℝ} {u v : ℝ → Space → ℝ}
    (hc : c ∈ Icc 52000 52002) (ht : θ ∈ Icc (15:ℝ) 15.01)
    (d : Depletion (law ht) (law ht) q 10 (kernel c θ) u v)
    (s : Stocks (rates hc ht d))

def alphaPop (ht : θ ∈ Icc (15:ℝ) 15.01) (c q : ℝ) (u v : ℝ → Space → ℝ) :=
  population ht c q u v (Function.uncurry (outAlpha θ)) 3

def neutronPop (ht : θ ∈ Icc (15:ℝ) 15.01) (c q : ℝ) (u v : ℝ → Space → ℝ) :=
  population ht c q u v (Function.uncurry (outNeutron θ)) 0

def kineticTest (m : ℝ) (p : Space) := Collision.H m p - m

def pressureTest (m : ℝ) (p : Space) := pressureAt m (kineticTest m p)

theorem kinetic_meas (m : ℝ) : Measurable (kineticTest m) := by
  unfold kineticTest Collision.H
  fun_prop

theorem pressure_meas (m : ℝ) : Measurable (pressureTest m) := by
  unfold pressureTest pressureAt kineticTest Collision.H
  fun_prop

include d

theorem identify_pop {out : Draw → Space} {φ : Space → ℝ} {B a : ℝ}
    (mo : Measurable out) (mf : Measurable φ) (pb : 0 ≤ B) (pa : 0 ≤ a)
    (b : ∀ z : Draw, kernel c θ z.1 ≠ 0 → ‖φ (out z)‖ ≤ B)
    {P : Space × Space → ℝ} (p : ∀ x, kernel c θ x ≠ 0 →
      (∫ y, φ (out (x,y)) ∂isotropic) = P x)
    {Y : ℝ → ℝ} (z : Y 0 = 0) (dy : ∀ r ∈ Icc (0:ℝ) 10,
      HasDerivAt Y (spent (law ht) (law ht) q (kernel c θ) u v P r - a*Y r) r)
    (h : t ∈ Icc (0:ℝ) 10) : (∫ x, φ x ∂population ht c q u v out a t) = Y t := by
  refine (event_source d mo).identify pa mf pb ?_ z ?_ h
  · exact fun _ w nz => b w (fun k => nz (by simp [birthWeight,events,k]))
  intro r hr
  rw [show (∫ x, φ x ∂Emitter.cloud (trials ht) out (birthWeight c θ q u v r)) =
    _ from emission d mo mf pb b p hr]
  exact dy r hr

include s

theorem populations_number (h : t ∈ Icc (0:ℝ) 10) :
    (alphaPop ht c q u v t).real univ = s.fast t ∧
    (neutronPop ht c q u v t).real univ = s.burn t := by
  have l : spent (law ht) (law ht) q (kernel c θ) u v (fun _ => 1) = (rates hc ht d).rate := by
    funext r
    simp only [spent,one_mul,rates,eventRate]
  have i := identify_pop ht d (outAlpha_measurable θ) (φ := fun _ => 1) measurable_const
    (B := 1) zero_le_one (a := 3) (by norm_num) (fun _ _ => by simp) (P := fun _ => 1)
    (fun _ _ => by simp) s.zf (fun r hr => by rw [l]; exact s.df r hr) h
  have j := identify_pop ht d (outNeutron_measurable θ) (φ := fun _ => 1) measurable_const
    (B := 1) zero_le_one (a := 0) le_rfl (fun _ _ => by simp) (P := fun _ => 1)
    (fun _ _ => by simp) s.zb (fun r hr => by rw [l,zero_mul,sub_zero]; exact s.db r hr) h
  simp only [integral_const,smul_eq_mul,mul_one] at i j
  exact ⟨i,j⟩

theorem alpha_moments (h : t ∈ Icc (0:ℝ) 10) :
    (∫ p, kineticTest Collision.A p ∂alphaPop ht c q u v t) = s.energy t ∧
    (∫ p, pressureTest Collision.A p ∂alphaPop ht c q u v t) = s.weight t := by
  have pt : 0 < θ := by linarith [ht.1]
  have j : Integrable (fun ω : Direction => (ω : Space)) isotropic :=
    Integrable.of_bound measurable_subtypeVal.aestronglyMeasurable 1 (isotropic_unit.mono fun _ l => l.le)
  constructor
  · refine identify_pop ht d (outAlpha_measurable θ) (kinetic_meas _) (B := 6100)
      (by norm_num) (by norm_num) ?_ (P := H θ) ?_ s.ze s.de h
    · intro z nz
      have b := (alphaU_bounds pt nz (v := z.2) (by simp)).1
      change ‖alphaEnergy θ z.1 z.2‖ ≤ _
      rw [Real.norm_of_nonneg (by linarith [b.1] : 0 ≤ alphaEnergy θ z.1 z.2)]
      exact b.2.le
    exact fun _ nz => directional_mean pt nz j isotropic_unit isotropic_center
  refine identify_pop ht d (outAlpha_measurable θ) (pressure_meas _) (B := 6100)
    (by norm_num) (by norm_num) ?_ (P := hαU θ isotropic Subtype.val) ?_ s.zw s.dw h
  · intro z nz
    obtain ⟨b,e,p⟩ := alphaU_bounds pt nz (v := z.2) (by simp)
    change ‖pressureAt Collision.A (alphaEnergy θ z.1 z.2)‖ ≤ _
    rw [← e,Real.norm_of_nonneg (by linarith [b.1,p.1] : 0 ≤ alphaU θ z.1 z.2)]
    exact p.2.trans b.2.le
  intro x nz
  exact integral_congr_ae (isotropic_unit.mono fun _ hn => (alphaU_bounds pt nz hn).2.1.symm)

omit s in
theorem neutron_moment (h : t ∈ Icc (0:ℝ) 10) :
    (∫ p, kineticTest Collision.N p ∂neutronPop ht c q u v t) =
      ∫ y in (0:ℝ)..t, Q*(rates hc ht d).rate y +
        spent (law ht) (law ht) q (kernel c θ) u v (incidentK θ) y - (rates hc ht d).power y := by
  have pt : 0 < θ := by linarith [ht.1]
  have b (z : Draw) (nz : kernel c θ z.1 ≠ 0) :
      ‖kineticTest Collision.N (outNeutron θ z.1 z.2)‖ ≤ 16290 := by
    change ‖neutronEnergy θ z.1 z.2‖ ≤ _
    obtain ⟨i,act,e,_,_⟩ := alpha_birth pt nz
    have f : Collision.labFrame (momenta θ z.1) = i.frame := by
      rw [e]
      exact Collision.Frame.eq_of_lab _ _ rfl i.lab_eq.symm
    have eq : neutronEnergy θ z.1 z.2 = i.neutronK z.2 := by rw [neutronEnergy,f]; rfl
    obtain ⟨l,r⟩ := i.neutron_window act (ω := z.2) (by simp)
    rw [eq,Real.norm_of_nonneg (by linarith : 0 ≤ i.neutronK z.2)]
    exact r.le
  have s₀ := event_source d (outNeutron_measurable θ)
  have w : Emitter.ActiveBound (Function.uncurry (outNeutron θ)) (birthWeight c θ q u v)
      (kineticTest Collision.N) 16290 :=
    fun _ z nz => b z (fun k => nz (by simp [birthWeight,events,k]))
  unfold neutronPop population
  rw [s₀.formula (a := 0) le_rfl (kinetic_meas _) (by norm_num) w h.1]
  simp only [zero_mul,neg_zero,exp_zero,one_mul]
  apply intervalIntegral.integral_congr
  intro y hy
  have m : y ∈ Icc (0:ℝ) 10 := Icc_subset_Icc_right h.2 (by rwa [uIcc_of_le h.1] at hy)
  exact (emission d (outNeutron_measurable θ) (kinetic_meas _) (B := 16290) (by norm_num)
    b (P := neutronMean θ isotropic Subtype.val) (fun _ _ => rfl) m).trans
    (neutron_rate d measurable_subtypeVal isotropic_unit isotropic_center m)

end Kernel
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

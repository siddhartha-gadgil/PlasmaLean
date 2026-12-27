/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGlobalEnergyContinuous
public import PlasmaLean.Design.CircularMovingGraphRelMildPath
public import TauCeti.Analysis.ODE.Gronwall.Integrable
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothReal

/-! # Shrinking spatial balls and preservation of vacuum -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Flight.Species
open Fields Set MeasureTheory Filter Topology
open scoped ENNReal

open MaxwellGroup


open Metric
open scoped NNReal

open Mild

variable (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (D H : Field)
  {s t ρ T : ℝ} (a : Space) (R : ℝ)
  {F : ℝ → Total → Total} {K : ℝ≥0} {x₀ : Total} {f : ℝ → Total}

def inside (a : Space) (r : ℝ) : Total →L[ℝ] Total :=
  ContinuousLinearMap.id ℝ Total - tail a r

theorem inside_ae (r : ℝ) (f : Total) :
    ⇑(inside a r f) =ᵐ[ν] (outside a r)ᶜ.indicator (⇑f) := by
  change ⇑(f - tail a r f) =ᵐ[ν] _
  filter_upwards [Lp.coeFn_sub f (tail a r f),tail_ae a r f] with z i e
  rw [i,Pi.sub_apply,e]
  by_cases b : z ∈ outside a r <;> simp [b]

theorem inside_le (r : ℝ) (f : Total) : ‖inside a r f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [inside_ae a r f] with x e
  rw [e]
  by_cases h : x ∈ outside a r <;> simp [h]

theorem inside_zero (r : ℝ) (f : Total) :
    inside a r f = 0 ↔ ∀ᵐ z ∂ν, z.1 ∈ closedBall a r → f z = 0 := by
  constructor
  · intro h
    have u := inside_ae a r f
    rw [h] at u
    filter_upwards [u,Lp.coeFn_zero ℝ 1 ν] with z e b hx
    rw [indicator_of_mem (show z ∈ (outside a r)ᶜ from not_lt.mpr (mem_closedBall.mp hx)),b] at e
    exact e.symm
  intro h
  apply Lp.ext
  filter_upwards [h,inside_ae a r f,Lp.coeFn_zero ℝ 1 ν] with z g e b
  rw [e,b]
  by_cases d : z ∈ outside a r
  · simp [d]
  rw [indicator_of_mem (show z ∈ (outside a r)ᶜ from d),g (mem_closedBall.mpr (le_of_not_gt (show ¬ r < dist z.1 a from d)))]
  rfl

theorem inside_joint {f : ℝ → Total} (c : Continuous f) :
    Continuous (fun t => ‖inside a (R-t) (f t)‖) := by
  have t : Continuous (fun t => ‖tail a (R-t) (f t)‖) := by
    simpa [Function.comp_def,sub_eq_add_neg] using
      (tail_joint a R (c.comp continuous_neg)).comp continuous_neg
  refine (c.norm.sub t).congr ?_
  intro s
  dsimp only [Pi.sub_apply]
  rw [L1.norm_eq_integral_norm,L1.norm_eq_integral_norm,L1.norm_eq_integral_norm,
    ← integral_sub (L1.integrable_coeFn _).norm (L1.integrable_coeFn _).norm]
  apply integral_congr_ae
  filter_upwards [inside_ae a (R-s) (f s),tail_ae a (R-s) (f s)] with x i j
  rw [i,j]
  by_cases h : x ∈ outside a (R-s) <;> simp [h]

theorem inside_lip (r : ℝ) {A : Total → Total}
    (b : LipschitzWith K A)
    (h : ∀ w : Total, (∀ᵐ z ∂ν, z.1 ∈ closedBall a r → w z = 0) →
      ∀ᵐ z ∂ν, z.1 ∈ closedBall a r → A w z = 0) (w : Total) :
    ‖inside a r (A w)‖ ≤ K * ‖inside a r w‖ := by
  have z : ∀ᵐ y ∂ν, y.1 ∈ closedBall a r → (w - inside a r w) y = 0 := by
    filter_upwards [inside_ae a r w,Lp.coeFn_sub w (inside a r w)] with y i j m
    rw [j,Pi.sub_apply,i,indicator_of_mem
      (show y ∈ (outside a r)ᶜ from not_lt.mpr (mem_closedBall.mp m)),sub_self]
  have i := (inside_zero _ _ _).mpr (h _ z)
  have u := b.norm_sub_le w (w-inside a r w)
  rw [sub_sub_cancel] at u
  refine le_trans ?_ u
  have j := inside_le a r (A w - A (w-inside a r w))
  rwa [map_sub,i,sub_zero] at j

theorem inside_carry (hr : 0 ≤ ρ) (h : s ≤ t) (w : Total) :
    ‖inside a (R-t) (carry (transport m q pm D H 1) ρ s t w)‖ ≤ ‖inside a (R-s) w‖ := by
  let U := transport m q pm D H 1 s t
  have z : ∀ᵐ y ∂ν, y.1 ∈ closedBall a (R-s) → (w - inside a (R-s) w) y = 0 := by
    filter_upwards [inside_ae a (R-s) w,Lp.coeFn_sub w (inside a (R-s) w)] with y i j m
    rw [j,Pi.sub_apply,i,indicator_of_mem
      (show y ∈ (outside a (R-s))ᶜ from not_lt.mpr (mem_closedBall.mp m)),sub_self]
  have sub : ∀ x ∈ (closedBall a (R-s))ᶜ, ∀ y, dist x y ≤ |t-s| → y ∈ (closedBall a (R-t))ᶜ := by
    intro x hx y i k
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at i
    apply hx
    exact mem_closedBall.mpr ((dist_triangle x y a).trans (by linarith [mem_closedBall.mp k]))
  have j := transported_support m q pm D H s t sub _ (z.mono (fun _ e l => e (not_not.mp l)))
  have eq := (inside_zero a (R-t) _).mpr (j.mono fun _ d l => d (not_not.mpr l))
  rw [map_sub,map_sub,sub_eq_zero] at eq
  rw [carried,map_smul,norm_smul,eq]
  have b : ‖WaveZone.survival ρ t s‖ ≤ 1 := by
    rw [WaveZone.survival,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
    nlinarith
  refine (mul_le_of_le_one_left (norm_nonneg _) b).trans ?_
  exact (inside_le a (R-t) (U (inside a (R-s) w))).trans_eq (U.norm_map _)
theorem inside_inequality (hr : 0 ≤ ρ) (g : Gain F K T)
    (loc : ∀ s ∈ Icc 0 T, ∀ w : Total, ‖inside a (R-s) (F s w)‖ ≤ K * ‖inside a (R-s) w‖)
    (off : ∀ᵐ z ∂ν, z.1 ∈ closedBall a R → x₀ z = 0)
    (u : Solves (transport m q pm D H 1) ρ F x₀ T f) (ht : t ∈ Icc 0 T) :
    ‖inside a (R-t) (f t)‖ ≤ 0 + K * ∫ s in (0:ℝ)..t, ‖inside a (R-s) (f s)‖ := by
  have c := ((streaming m q pm D H).carry_cont ρ).comp
    (continuous_id.prodMk (continuous_const (y:=t) |>.prodMk (g.along u.cont)))
  simp only [Function.comp_def, id_eq] at c
  have i := c.intervalIntegrable (μ := volume) 0 t
  rw [u.equation t ht,map_add,← (inside a (R-t)).intervalIntegral_comp_comm i]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have h := inside_carry m q pm D H a R hr ht.1 x₀
    rwa [sub_zero,(inside_zero _ _ _).mpr off,norm_zero] at h
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le ht.1 _
    (((inside_joint a R u.cont).const_mul (K:ℝ)).intervalIntegrable ..)
  exact ae_of_all _ fun s hs =>
    (inside_carry m q pm D H a R hr hs.2 _).trans
      (loc s ⟨hs.1.le,hs.2.trans ht.2⟩ (f s))

theorem mild_inside (hr : 0 ≤ ρ) (g : Gain F K T)
    (loc : ∀ s ∈ Icc 0 T, ∀ w : Total, ‖inside a (R-s) (F s w)‖ ≤ K * ‖inside a (R-s) w‖)
    (off : ∀ᵐ z ∂ν, z.1 ∈ closedBall a R → x₀ z = 0)
    (u : Solves (transport m q pm D H 1) ρ F x₀ T f) (ht : t ∈ Icc 0 T) :
    ∀ᵐ z ∂ν, z.1 ∈ closedBall a (R-t) → f t z = 0 := by
  have e : ∀ s ∈ Icc 0 T, ‖inside a (R-s) (f s)‖ ≤
      0 + K * ∫ r in (0:ℝ)..s, ‖inside a (R-r) (f r)‖ :=
    fun _ hs => inside_inequality m q pm D H a R hr g loc off u hs
  have z := TauCeti.le_mul_exp_of_le_add_mul_integral
    (inside_joint a R u.cont).continuousOn.integrableOn_Icc K.val_nonneg
    ((ae_restrict_mem measurableSet_Icc).mono e) ht (e t ht)
  rw [zero_mul] at z
  exact (inside_zero _ _ _).mp (norm_le_zero_iff.mp z)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Flight.Species

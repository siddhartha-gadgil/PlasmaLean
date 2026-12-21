/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularUniformPressure
public import PlasmaLean.Design.CircularRise
public import PlasmaLean.Design.CircularLevelChart

/-! # Straightening the viscosity pressure potential on the angular cover -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {R z : ℝ → ℝ → ℝ} {ι : ℝ}

/-- The pressure potential itself gives the second angular coordinate, up to
normalization by its period. Both coordinate changes are Lipschitz. -/
theorem IrrationalTorus.pressure_chart (h : IrrationalTorus p R z ι) (hh : IsHarmonic p) :
    let K := torusMap R z
    let B := target p ∘ K
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      let A := pressureMetric K B t
      let m := criticalPeriod A
      ∃ (F : ℝ × ℝ → ℝ) (C : NNReal) (H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (M N : NNReal),
        LipschitzWith C F ∧ PeriodLift A m F ∧ ViscosityEikonal A F ∧ PressureTests K B t F ∧
        RisesAlong F (ι,1) d ∧ 4*π < m ∧ LipschitzWith M H ∧ LipschitzWith N H.symm ∧
        (∀ q, F q = (m/(2*π)) * (H q).2) ∧
        (∀ q, ∃ s : ℝ, H q = q+s • (ι,1)) ∧
        (∀ q, H (q+(2*π,0)) = H q+(2*π,0)) ∧
        (∀ q, H (q+(0,2*π)) = H q+(0,2*π)) := by
  intro K B
  obtain ⟨b,_,pb,_,bounds⟩ := h.seed_norm_bounds hh
  obtain ⟨w,a,pa,_,_,_,clock⟩ := h.smooth_clock
  let d := a*(b^2/2)
  have pd : 0 < d := by unfold d; positivity
  refine ⟨d,pd,?_⟩
  filter_upwards [h.uniform_pressure hh pb,self_mem_nhdsWithin] with t hp pt
  intro A m
  obtain ⟨F,C,lf,per,sol,tests,law,_⟩ := hp
  have emb := h.2.2.2.2.1
  have rise : RisesAlong F (ι,1) d := by
    intro x s ps
    refine rise_along lf ?_ x ps
    intro q df
    obtain ⟨eq,small,_⟩ := law q df
    have lb : b^2/2 ≤ ⟪surfaceGrad K F q,B q⟫ := by
      have e : 0 < t := pt
      nlinarith [norm_sub_sq_real (surfaceGrad K F q) (B q), (bounds q).1,
        norm_nonneg (surfaceGrad K F q - B q)]
    rw [← (surfaceGrad_spec (F := F) (emb.immersion q)).2,(clock q).2,real_inner_smul_right]
    exact mul_le_mul (clock q).1 lb (by positivity) (pa.le.trans (clock q).1)
  have pm : 4*π < m := (h.seed_form hh).critical_gt emb (show 0 < t from pt) (by positivity)
  let k := m/(2*π)
  have pk : 0 < k := div_pos ((by positivity : 0 < 4*π).trans pm) two_pi_pos
  let G := fun x : ℝ × ℝ => k*x.2
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight k
  have lg : LipschitzWith ‖L‖₊ G := by
    simpa [L,G,mul_comm,Function.comp_def] using L.lipschitzWith.comp
      (LipschitzWith.prod_snd (α := ℝ) (β := ℝ))
  have rg : RisesAlong G (ι,1) k := by
    intro q s _
    simp [G]
    linarith
  obtain ⟨H,M,N,l,r,e,line,shift⟩ := rise.chart pd rg pk lf lg
  refine ⟨F,C,H,M,N,lf,per,sol,tests,rise,pm,l,r,fun q => (e q).symm,line,
    shift _ 0 ?_ ?_,shift _ m ?_ ?_⟩
  · rintro ⟨x,u⟩
    simpa using per.2.1 x u
  · simp [G]
  · rintro ⟨x,u⟩
    simpa using per.2.2 x u
  · intro q
    simp [G,mul_add,k,div_mul_cancel₀ _ two_pi_pos.ne']

end PlasmaLean.Circular.Construction.Flow

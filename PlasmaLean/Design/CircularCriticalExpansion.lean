/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCriticalTrace
public import PlasmaLean.Design.CircularEikonalUpgrade
public import PlasmaLean.Design.CircularMetricSandwich

/-! # A fifth-order enclosure of the attained critical period -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {R z : ℝ → ℝ → ℝ} {ι t : ℝ}

theorem IrrationalTorus.seed_period_obstruction (h : IrrationalTorus p R z ι)
    (hh : IsHarmonic p) (ht : 0 < t) {F : ℝ × ℝ → ℝ}
    (fx : ∀ x u, F (x+2*π,u) = F (x,u)) (ft : ∀ x u, F (x,u+2*π) = F (x,u)+4*π)
    (law : ∀ᵐ q ∂volume.prod volume, ‖surfaceGrad (torusMap R z) F q‖^2 -
      ‖target p (torusMap R z q)‖^2 = 2*t) : ¬ ContDiff ℝ 2 F := by
  intro cf
  have b := h.seed_form hh
  have x := smooth_eikonal_trace h.2.2.2.2.1 b.1.continuous cf (by positivity : 0 < 4*π)
    fx ft law
  exact (h.critical_trace hh ht).1.ne (x.critical h.2.2.2.2.1 b ht)

theorem IrrationalTorus.critical_expansion_jet (h : IrrationalTorus p R z ι)
    (hh : IsHarmonic p) :
    let K := torusMap R z
    let B := target p ∘ K
    ∃ (C : ℝ) (m : ℝ → ℝ), 0 < C ∧ QuarticPeriod m ∧ PressureJet K B m ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < m t ∧
        |criticalPeriod (pressureMetric K B t) / m t - 1| ≤ C*t^5 := by
  intro K B
  obtain ⟨X,a,hx,dx⟩ := h.solve_trace 13 (by norm_num) (g := fun _ => 1)
    contDiff_const (fun _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨A,pa,ba⟩ := periodic_bound hx.1.continuous hx.2.1 hx.2.2.1
  have bound (q) : 1 ≤ A*‖B q‖^2 := by
    have b := abs_real_inner_le_norm (X q) (B q)
    have eq : ⟪X q,B q⟫ = 1 := dx q
    rw [eq,abs_one] at b
    have sq := pow_le_pow_left₀ zero_le_one b 2
    rw [mul_pow,one_pow] at sq
    exact sq.trans (mul_le_mul_of_nonneg_right (ba q) (sq_nonneg _))
  obtain ⟨D,U,m,pd,_,_,poly,jet,form,small⟩ := h.quartic_pressure_jet hh
  refine ⟨A*D,m,by positivity,poly,jet,?_⟩
  have near : ∀ᶠ t : ℝ in 𝓝 0, A*(D*t^5) < 1/2 := by
    have c : Continuous (fun t : ℝ => A*(D*t^5)) := by fun_prop
    exact c.continuousAt.eventually (gt_mem_nhds (by norm_num : A*(D*(0:ℝ)^5) < 1/2))
  filter_upwards [self_mem_nhdsWithin,small.filter_mono nhdsWithin_le_nhds,
    near.filter_mono nhdsWithin_le_nhds] with t ht data st
  change 0 < t at ht
  let e := D*t^5
  have both (q) := metric_sandwich pa (bound q) ht.le (e := e)
    (by unfold e; positivity) st.le (U := U t q)
    (by simpa only [abs_of_pos ht,e,B,K,Function.comp_apply] using (data.2 q).2)
  have emb := h.2.2.2.2.1
  have b := h.seed_form hh
  have best := (b.critical emb ht.le).1
  have al : Allowed (pressureMetric K B t) (criticalPeriod (pressureMetric K B t)) := best.1
  have lo : (1-A*e)*m t ≤ criticalPeriod (pressureMetric K B t) :=
    best.2 (((form t).smul (1-A*e)).allowed (fun q => (both q).1))
  have hi := al.compare (pressureMetric_regular emb b ht.le).1 ((form t).smul (1+A*e))
    (mul_pos (by unfold e; positivity) data.1) (fun _ => by positivity) (fun q => (both q).2)
  refine ⟨data.1,abs_le.mpr ⟨?_,?_⟩⟩
  · rw [le_sub_iff_add_le,le_div_iff₀ data.1]
    unfold e at lo
    linarith
  · rw [sub_le_iff_le_add,div_le_iff₀ data.1]
    unfold e at hi
    linarith

theorem IrrationalTorus.critical_expansion (h : IrrationalTorus p R z ι)
    (hh : IsHarmonic p) :
    let K := torusMap R z
    let B := target p ∘ K
    ∃ (C : ℝ) (m : ℝ → ℝ), 0 < C ∧ QuarticPeriod m ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < m t ∧
        |criticalPeriod (pressureMetric K B t) / m t - 1| ≤ C*t^5 := by
  obtain ⟨C,m,cp,poly,_,approx⟩ := h.critical_expansion_jet hh
  exact ⟨C,m,cp,poly,approx⟩

end PlasmaLean.Circular.Construction.Flow

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphIdealTraceGap

/-! # Ellipticity of angular first derivatives from realized trace pairs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric
open CoilControl SmoothBoundary

variable {A B A' B' : Map3} {c l : ℝ}

theorem TraceGap.scale (g : TraceGap A B c) (pl : 0 < l)
    (ea : ∀ q, A' q = l • A q) (eb : ∀ q, B' q = l • B q) :
    TraceGap A' B' (l*c) := by
  intro q u
  rw [ea,eb,smul_comm u.1 l,smul_comm u.2 l,← smul_add,norm_smul,Real.norm_of_nonneg pl.le,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (g q u) pl.le

private theorem coeff_le (p : Plane →L[ℝ] ℝ) (U V x : Plane) :
    ‖p (x.1 • U + x.2 • V)‖ ≤ ‖x‖ * (|p U| + |p V|) := by
  rw [map_add,map_smul,map_smul,mul_add]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs (p U),Real.norm_eq_abs (p V)]
  exact add_le_add (mul_le_mul_of_nonneg_right (norm_fst_le x) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (norm_snd_le x) (abs_nonneg _))

/-- Lower bound on the principal symbol for each angular covector, valid
also when the chart and the two tangent fields come from a moved stack. -/
theorem TraceGap.symbol (g : TraceGap A B c) (pc : 0 < c) (q : Plane)
    {D : Plane →L[ℝ] Space} {U V : Plane} (ea : D U = A q) (eb : D V = B q)
    (p : Plane →L[ℝ] ℝ) : c * ‖p‖ ≤ ‖D‖ * (|p U| + |p V|) := by
  let T : Plane →ₗ[ℝ] Plane :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight U + (LinearMap.snd ℝ ℝ ℝ).smulRight V
  have bd (x : Plane) : c * ‖x‖ ≤ ‖D‖ * ‖T x‖ := by
    have e := g q x
    rw [← ea,← eb,← map_smul,← map_smul,← map_add] at e
    exact e.trans (D.le_opNorm (T x))
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro x hx
    have e := bd x
    rw [hx,norm_zero,mul_zero] at e
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right e pc)
  have sur := LinearMap.injective_iff_surjective.mp inj
  rw [mul_comm,← le_div_iff₀ pc]
  apply p.opNorm_le_bound (by positivity)
  intro y
  obtain ⟨x,rfl⟩ := sur y
  refine (coeff_le p U V x).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ pc]
  linarith only [mul_le_mul_of_nonneg_right (bd x) (add_nonneg (abs_nonneg (p U)) (abs_nonneg (p V)))]


/-- A doubly periodic regular chart gives a uniform constant in the
angular estimate. No analytic extension of either side is required. -/
theorem TraceGap.uniform_symbol (g : TraceGap A B c) (pc : 0 < c)
    {R z : ℝ → ℝ → ℝ} (tor : PeriodicC2Torus R z) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : Plane, ∀ U V : Plane,
      fderiv ℝ (torusMap R z) q U = A q → fderiv ℝ (torusMap R z) q V = B q →
      ∀ p : Plane →L[ℝ] ℝ, C * ‖p‖ ≤ |p U| + |p V| := by
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,b⟩ := cp.exists_bound_of_continuousOn
    (tor.contDiff_torusMap.continuous_fderiv (by norm_num)).continuousOn
  have pm : 0 < |M| + 1 := by positivity
  refine ⟨c/(|M|+1),div_pos pc pm,?_⟩
  intro q U V ea eb p
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos q.1 0
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos q.2 0
  rw [zero_add] at hm hn
  let r : Plane := (q.1-m • (2*π),q.2-n • (2*π))
  have hr : r ∈ angularCell := ⟨Ico_subset_Icc_self hm,Ico_subset_Icc_self hn⟩
  let d : Plane := (2*π*m,2*π*n)
  have eq : r + d = q := by ext <;> simp [r,d,zsmul_eq_mul,mul_comm]
  have per : (fun x => torusMap R z (x+d)) = torusMap R z :=
    funext fun x => periodic_add_int tor.periodicTorus.torusMap_add_θ
      tor.periodicTorus.torusMap_add_φ x m n
  have up : ‖fderiv ℝ (torusMap R z) q‖ ≤ |M| + 1 := by
    rw [← eq,← fderiv_comp_add_right,per]
    exact (b r hr).trans (by linarith [le_abs_self M])
  rw [div_mul_eq_mul_div,div_le_iff₀ pm,mul_comm _ (|M| + 1)]
  exact (g.symbol pc q ea eb p).trans (mul_le_mul_of_nonneg_right up (by positivity))


/-- Transfer both gaps to the actual one-sided values of the three fields. -/
theorem physical_gaps {K Ω : Set Space} {n : ℕ} {j : Jet K n}
    {D E : Map3} (v : TraceVacuum l j A B D E)
    (pl : 0 < l) (gi : TraceGap A B c) (go : TraceGap D E c)
    {H : Space → Space} (vac : VacuumField Ω H) (sub : K ⊆ Ω) (ej : j = jet K n H) :
    TraceGap (v.F ∘ torusMap v.R v.z) (v.G ∘ torusMap v.R v.z) (l*c) ∧
    TraceGap (v.G ∘ torusMap v.S v.w) ((H+v.correction.Y) ∘ torusMap v.S v.w) (l*c) := by
  refine ⟨gi.scale pl v.trace₁ v.trace₂,go.scale pl v.trace₃ ?_⟩
  intro q
  have e := v.trace₄ q
  have eval (x : ↥K) : jetValue j x = H x := by rw [ej,jetValue_vacuum vac sub]
  rw [eval] at e
  exact e

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularDirectionStability
public import PlasmaLean.Design.CircularIncrementControl
public import PlasmaLean.Design.CircularSeedMetric
public import PlasmaLean.Design.CircularSeedTaylor
public import PlasmaLean.Design.CircularViscosityPressure
public import PlasmaLean.Design.CircularTraceLift

/-! # Uniform direction control for the viscosity pressure trace -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

open Fields Forms Contract
open scoped RealInnerProductSpace

variable {A : (ℝ × ℝ) → (ℝ × ℝ →L[ℝ] Space)} {F H : ℝ × ℝ → ℝ}
variable {S : Set (ℝ × ℝ)}


variable {q : ℝ × ℝ} {m δ : ℝ}


variable {R z : ℝ → ℝ → ℝ} {ι : ℝ}

theorem IrrationalTorus.seed_norm_bounds (h : IrrationalTorus p R z ι) (hh : IsHarmonic p) :
    let B := target p ∘ torusMap R z
    ∃ b L : ℝ, 0 < b ∧ 0 < L ∧ ∀ q, b ≤ ‖B q‖ ∧ ‖B q‖ ≤ L := by
  intro B
  obtain ⟨X,_,x,dx⟩ := h.solve_trace 13 (by norm_num) (g := fun _ => 1)
    contDiff_const (fun _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨M,pm,bm⟩ := periodic_bound x.1.continuous x.2.1 x.2.2.1
  have s := h.seed_form hh
  obtain ⟨N,pn,bn⟩ := periodic_bound s.1.continuous s.2.1 s.2.2.1
  refine ⟨1/√M,√N,by positivity,by positivity,fun q => ⟨?_,le_sqrt_of_sq_le (bn q)⟩⟩
  have c := real_inner_le_norm (X q) (B q)
  have e : ⟪X q,B q⟫ = 1 := dx q
  rw [e] at c
  rw [div_le_iff₀ (by positivity : 0 < √M),mul_comm]
  exact c.trans (mul_le_mul_of_nonneg_right (le_sqrt_of_sq_le (bm q)) (norm_nonneg _))

theorem IrrationalTorus.uniform_direction (h : IrrationalTorus p R z ι) (hh : IsHarmonic p)
    {ε : ℝ} (pe : 0 < ε) :
    let K := torusMap R z
    let B := target p ∘ K
    ∀ᶠ t : ℝ in 𝓝[>] 0, let A := pressureMetric K B t
      ∀ F, PeriodLift A (criticalPeriod A) F → ViscosityEikonal A F →
        ∀ q, DifferentiableAt ℝ F q →
          ‖direction (surfaceGrad K F q) - direction (B q)‖ < ε := by
  intro K B
  have emb := h.2.2.2.2.1
  have seed : TraceForm K B 1 (4*π) := h.seed_form hh
  obtain ⟨b,_,pb,_,bounds⟩ := h.seed_norm_bounds hh
  have nz (q) : B q ≠ 0 := norm_pos_iff.mp (pb.trans_le (bounds q).1)
  obtain ⟨c,C,cp,Cp,metric⟩ := pressure_metric_bounds emb seed nz
  obtain ⟨w,δ,pd,cw,wx,wt,d⟩ := h.smooth_clock
  obtain ⟨M,mp,wb⟩ := periodic_scalar_bound cw.continuous wx wt
  obtain ⟨G,cg,gx,gt,dual⟩ := seed.2.2.2.2
  have c2 : ContDiff ℝ 2 G := by simpa using cg
  obtain ⟨E,ep,lg,taylor⟩ := seed_taylor c2 gx gt
  obtain ⟨r,rp,stable⟩ := direction_stability cp Cp ep pe
  obtain ⟨η,hη,control⟩ := increment_control h.1 Cp ep (sq_pos_of_pos rp)
  filter_upwards [Ioo_mem_nhdsGT (show 0 < min 1 (min (η/M) (r/(C/b^2))) by positivity)]
    with t small
  obtain ⟨tp,lt⟩ := small
  obtain ⟨one,lt⟩ := lt_min_iff.mp lt
  obtain ⟨l₁,l₂⟩ := lt_min_iff.mp lt
  intro A F per sol q df
  obtain ⟨boundsA,lip⟩ := metric t ⟨tp.le,one.le⟩
  have ca := (pressureMetric_regular emb seed tp.le).1
  have high := fun x v => (boundsA x v).2
  have slope := seed_slope dual (fun x => (d x).2) (fun x => pd.le.trans (d x).1)
    (fun x => (le_abs_self _).trans (wb x)) tp.le
  have inc := control ca high per (c2.differentiable (by norm_num)) gx gt lg
    (seed.critical emb tp.le).2.1 (by positivity : 0 ≤ t*M) ((lt_div_iff₀ mp).mp l₁).le slope
  have approx := seed_metric_error dual nz (fun q => (bounds q).1) pb
    (fun q v => ((metric 0 ⟨le_rfl,zero_le_one⟩).1 q v).2) tp.le
  have tests := sol.pressure_tests emb.immersion tp.le ca per.1
  have eq := (tests q F df rfl).2 (Eventually.of_forall fun _ => le_rfl)
  have pn : 0 < ‖surfaceGrad K F q‖ := by
    apply norm_pos_iff.mpr
    intro z
    rw [z,norm_zero] at eq
    have z' : 0 < ‖B q‖^2 + 2*t := by positivity
    linarith
  refine stable sol per.1 (fun x v => (boundsA x v).1) high lip inc taylor
    (fun v => (approx q v).trans ?_) (norm_smul_inv_norm (𝕜 := ℝ) (nz q)) df
    (norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.mp pn)) ?_
  · have e := (lt_div_iff₀ (by positivity : 0 < C/b^2)).mp l₂
    rw [mul_comm t] at e
    exact add_le_add_right (mul_le_mul_of_nonneg_right e.le (norm_nonneg _)) _
  · intro v
    change _ = ⟪‖surfaceGrad K F q‖⁻¹ • surfaceGrad K F q,pressureMetric K B t q v⟫
    rw [pressureMetric,smul_apply,real_inner_smul_left,real_inner_smul_right,← eq,
      sqrt_sq pn.le,inv_mul_cancel_left₀ pn.ne',(surfaceGrad_spec (F := F) (emb.immersion q)).2]

end PlasmaLean.Circular.Construction.Flow

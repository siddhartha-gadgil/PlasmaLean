/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSeparateDuals

/-! # Transverse regularity of pressure traces at small positive jumps -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {A : ℝ × ℝ → ℝ × ℝ →L[ℝ] Space} {F G : ℝ × ℝ → ℝ}
variable {c C D r ε : ℝ} {q : ℝ × ℝ}

variable {R : ℝ} {L : NNReal} {P : ℝ × ℝ →L[ℝ] ℝ}


variable {p : Poly} {U z : ℝ → ℝ → ℝ} {ι : ℝ}

theorem transverse_diff (lf : LipschitzWith L F) (h : SecondBound F D R)
    (pd : 0 < D) (pr : 0 < R)
    (sep : ∀ q P Q, Reachable F q P → Reachable F q Q → P ≠ Q →
      ∀ v, v ≠ 0 → Transverse ι ε v → P v ≠ Q v)
    {γ : ℝ → ℝ × ℝ} {s : ℝ} (dγ : DifferentiableAt ℝ γ s)
    (n : deriv γ s ≠ 0) (tr : Transverse ι ε (deriv γ s)) :
    DifferentiableAt ℝ (F ∘ γ) s ↔ DifferentiableAt ℝ F (γ s) := by
  refine ⟨?_,fun d => d.comp s dγ⟩
  intro d
  obtain ⟨J,r⟩ := reachable_exists lf (γ s)
  apply (r.differentiable_of_unique h pd pr lf ?_).differentiableAt
  intro Q a
  by_contra ne
  exact sep _ _ _ a r ne _ n tr ((a.along h pd pr lf dγ d).symm.trans (r.along h pd pr lf dγ d))

theorem IrrationalTorus.corner_graphs (h : IrrationalTorus p U z ι) (hh : IsHarmonic p)
    {ε : ℝ} (pe : 0 < ε) :
    let K := torusMap U z
    let B := target p ∘ K
    ∀ᶠ t : ℝ in 𝓝[>] 0, let A := pressureMetric K B t
      ∃ (F : ℝ × ℝ → ℝ) (L : NNReal) (O : Space → Space),
        LipschitzWith L F ∧ PeriodLift A (criticalPeriod A) F ∧ ViscosityEikonal A F ∧
        PressureTests K B t F ∧ SelectedTrace K B t F O ∧ GraphCover F ι ε ∧
        (∀ u, {x : ℝ | ¬ DifferentiableAt ℝ F (x,u)}.Countable) ∧
        (∀ (γ : ℝ → ℝ × ℝ) (s : ℝ), DifferentiableAt ℝ γ s → deriv γ s ≠ 0 →
          Transverse ι ε (deriv γ s) →
          (DifferentiableAt ℝ (F ∘ γ) s ↔ DifferentiableAt ℝ F (γ s))) ∧
        (∀ x u, DifferentiableAt ℝ (fun y => F (y,u)) x ↔ DifferentiableAt ℝ F (x,u)) := by
  intro K B
  have emb := h.2.2.2.2.1
  have b := h.seed_form hh
  obtain ⟨a,M,pa,pm,bounds⟩ := h.seed_norm_bounds hh
  have nz (q) : B q ≠ 0 := norm_pos_iff.mp (pa.trans_le (bounds q).1)
  obtain ⟨c,C,cp,Cp,metric⟩ := pressure_metric_bounds emb b nz
  have low (q v) : (c/M)*‖v‖ ≤ ‖fderiv ℝ K q v‖ := by
    have e := ((metric 0 ⟨le_rfl,zero_le_one⟩).1 q v).1
    simp only [pressureMetric,smul_apply,mul_zero,add_zero,sqrt_sq (norm_nonneg _),
      norm_smul,Real.norm_of_nonneg (norm_nonneg _)] at e
    rw [div_mul_eq_mul_div,div_le_iff₀ pm,mul_comm _ M]
    exact e.trans (mul_le_mul_of_nonneg_right (bounds q).2 (norm_nonneg _))
  obtain ⟨w,d,pd,cw,wx,wt,clock⟩ := h.smooth_clock
  obtain ⟨N,pn,wb⟩ := periodic_scalar_bound cw.continuous wx wt
  obtain ⟨δ,pδ,radius⟩ := transverse_radius ι pe
  let η := (c/M)*δ/(2*N)
  have pη : 0 < η := by unfold η; positivity
  have small : N*η < (c/M)*δ := by
    unfold η
    field_simp
    norm_num
  filter_upwards [h.uniform_pressure hh pη,Ioo_mem_nhdsGT zero_lt_one] with t ht tp
  intro A
  obtain ⟨F,L,lf,per,sol,tests,law,_⟩ := ht
  obtain ⟨O,sel⟩ := b.select emb nz tp.1.le lf per sol (fun x d => (law x d).1)
  obtain ⟨bd,lip⟩ := metric t ⟨tp.1.le,tp.2.le⟩
  obtain ⟨D,R,pD,pR,sb⟩ := second_bound sol per.1 cp Cp (fun x v => (bd x v).1)
    (fun x v => (bd x v).2) lip
  have ck := emb.contDiff_torusMap.continuous_fderiv (by norm_num)
  have sep (q P Q) (r : Reachable F q P) (s : Reachable F q Q) (ne : P ≠ Q) :
      ∀ v, v ≠ 0 → Transverse ι ε v → P v ≠ Q v := by
    have near (J : ℝ × ℝ →L[ℝ] ℝ) (j : Reachable F q J) : ‖surfaceGrad K J q-B q‖ ≤ η := by
      obtain ⟨x,dx,tx,dp⟩ := j
      have l := surfaceGrad_limit tx dp ck (emb.immersion q)
      exact le_of_tendsto (l.sub ((b.1.continuous.tendsto q).comp tx)).norm
        (Eventually.of_forall fun n => (law (x n) (dx n)).2.1.le)
    have dual (J : ℝ × ℝ →L[ℝ] ℝ) (v) : ⟪surfaceGrad K J q,fderiv ℝ K q v⟫ = J v := by
      rw [(surfaceGrad_spec (F := J) (emb.immersion q)).2,J.hasFDerivAt.fderiv]
    have bal (J) (j : Reachable F q J) := j.balance ck (emb.immersion q) b.1.continuous
      (fun x d => (law x d).1)
    exact separate_duals ne (dual P) (dual Q) (surfaceGrad_spec (emb.immersion q)).1
      (surfaceGrad_spec (emb.immersion q)).1 ((bal P r).trans (bal Q s).symm)
      (clock q).2 (pd.trans_le (clock q).1) ((le_abs_self _).trans (wb q)) (low q)
      (by positivity) small (near P r) (near Q s) radius
  have cover := graph_cover pe sb pD pR lf sep
  refine ⟨F,L,O,lf,per,sol,tests,sel,cover,cover.section_countable,
    fun _ _ => transverse_diff lf sb pD pR sep,?_⟩
  intro x u
  have e : HasDerivAt (fun y : ℝ => (y,u)) (1,0) x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const _ _)
  exact transverse_diff lf sb pD pR sep e.differentiableAt (by rw [e.deriv]; simp)
    (by rw [e.deriv]; simp [Transverse])

end PlasmaLean.Circular.Construction.Flow

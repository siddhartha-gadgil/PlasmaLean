/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularUniformDirection
public import PlasmaLean.Design.CircularAnchorDerivative

/-! # Regularity of pressure traces and their common values at critical anchors -/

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

theorem surfaceGrad_continuousOn {K : ℝ × ℝ → Space} {F : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (ck : Continuous (fderiv ℝ K)) (cf : ContinuousOn (fderiv ℝ F) S)
    (hi : ∀ q, Function.Injective (fderiv ℝ K q)) : ContinuousOn (surfaceGrad K F) S := by
  have A := ck.continuousOn (s := S) |>.clm_apply (continuousOn_const (c := ((1,0) : ℝ × ℝ)))
  have B := ck.continuousOn (s := S) |>.clm_apply (continuousOn_const (c := ((0,1) : ℝ × ℝ)))
  have u := cf.clm_apply (continuousOn_const (c := ((1,0) : ℝ × ℝ)))
  have v := cf.clm_apply (continuousOn_const (c := ((0,1) : ℝ × ℝ)))
  have a := A.inner (𝕜 := ℝ) A
  have b := A.inner (𝕜 := ℝ) B
  have c := B.inner (𝕜 := ℝ) B
  have den := (a.mul c).sub (b.pow 2)
  have hn := fun q (_ : q ∈ S) => (surface_gram_pos (hi q)).ne'
  exact ((((c.mul u).sub (b.mul v)).div den hn).smul A).add
    ((((a.mul v).sub (b.mul u)).div den hn).smul B)

theorem IrrationalTorus.pressure_regularity (h : IrrationalTorus p R z ι) (hh : IsHarmonic p)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    let K := torusMap R z
    let B := target p ∘ K
    let A := pressureMetric K B t
    let m := criticalPeriod A
    let S := {q | CriticalAnchor A m q}
    S.Nonempty ∧ IsClosed S ∧
    ∃ F, PeriodLift A m F ∧ ViscosityEikonal A F ∧ PressureTests K B t F ∧
      ContinuousOn (surfaceGrad K F) {q | DifferentiableAt ℝ F q} ∧
      (∀ q, LowerContact F q ↔ DifferentiableAt ℝ F q) ∧
      (ViscosityEikonal A (-F) ↔ ContDiff ℝ 1 F) ∧
      (∀ G, PeriodLift A m G → ContinuousOn (surfaceGrad K G) S ∧ ∀ q ∈ S,
        HasFDerivAt G (fderiv ℝ F q) q ∧ surfaceGrad K G q = surfaceGrad K F q ∧
        ‖surfaceGrad K G q‖^2 = ‖B q‖^2 + 2*t) := by
  intro K B A m S
  have emb := h.2.2.2.2.1
  have seed := h.seed_form hh
  obtain ⟨b,_,pb,_,bounds⟩ := h.seed_norm_bounds hh
  have nz (q) : B q ≠ 0 := norm_pos_iff.mp (pb.trans_le (bounds q).1)
  obtain ⟨c,C,cp,Cp,metric⟩ := pressure_metric_bounds emb seed nz
  obtain ⟨bd,lip⟩ := metric t ht
  have lo := fun q v => (bd q v).1
  have hi := fun q v => (bd q v).2
  obtain ⟨ca,px,pt,_⟩ := pressureMetric_regular emb seed ht.1
  obtain ⟨F,L,lf,per,sol,tests,law⟩ := seed.viscosity emb ht.1
  obtain ⟨D,R,pd,pr,k⟩ := second_bound sol per.1 cp Cp lo hi lip
  have cont := surfaceGrad_continuousOn (K := K)
    (emb.contDiff_torusMap.continuous_fderiv (by norm_num)) (k.continuousOn pd pr lf) emb.immersion
  refine ⟨critical_anchor px pt (seed.critical emb ht.1).1,?_,F,per,sol,tests,cont,
    fun _ => k.contact_iff pd pr,sol.reverse_iff per.1 cp Cp lo hi lip,?_⟩
  · rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro q nq
    change ¬ CriticalAnchor A m q at nq
    unfold CriticalAnchor at nq
    push Not at nq
    obtain ⟨G,g,d,dp,sl⟩ := nq
    exact mem_of_superset ((Slack.open_set A G d).mem_nhds sl)
      (fun _ sx hx => hx G g d dp sx)
  intro G g
  have d (q) (hq : CriticalAnchor A m q) := hq.differentiable ca px pt cp Cp lo hi lip per
  have e (q) (hq : CriticalAnchor A m q) := hq.common ca px pt cp Cp lo hi lip per g
  have eq (q) (hq : q ∈ S) : surfaceGrad K G q = surfaceGrad K F q := by
    unfold surfaceGrad
    rw [(e q hq).fderiv]
  refine ⟨(cont.mono (fun q hq => d q hq)).congr eq,?_⟩
  intro q hq
  exact ⟨e q hq,eq q hq,by rw [eq q hq,law q (d q hq)]⟩

end PlasmaLean.Circular.Construction.Flow

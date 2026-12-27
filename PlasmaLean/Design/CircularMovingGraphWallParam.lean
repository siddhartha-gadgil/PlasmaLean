/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallPullMotion
public import PlasmaLean.Design.CircularMovingGraphWallSmall
public import PlasmaLean.Design.CircularMovingGraphMovedFramePair

/-! # Small Piola errors along moving interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank

def piolaTrace (Ψ : Space ≃ₜ Space) (i : CurvedFace) (Y : Plane → Space) (q : Plane) :=
  faceJac (movedPoint Ψ i) q • ((fderiv ℝ Ψ (i.toTestFace.map q)).inverse (Y q))


theorem label_uniform {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P} (r : P → Plane → ℝ)
    (cr : ∀ q, ContDiffAt ℝ 2 (Function.uncurry r) (p,q)) (z : r p = 0)
    {M : ℝ} (pm : 0 < M) :
    ∀ᶠ a in 𝓝 p, ∀ q ∈ angularCell, ‖r a q‖ ≤ M ∧ ‖fderiv ℝ (r a) q‖ ≤ M := by
  let S := {x : P × Plane | ‖r x.1 x.2‖ ≤ M ∧ ‖fderiv ℝ (r x.1) x.2‖ ≤ M}
  have ok : ({p} : Set P) ×ˢ angularCell ⊆ interior S := by
    rintro ⟨x,q⟩ ⟨(rfl : x = p),_⟩
    have c : ContDiffAt ℝ 2 (Function.uncurry (fun x : P × Plane => r x.1))
        ((x,q),q) := (cr q).comp (f := fun a : (P × Plane) × Plane => (a.1.1,a.2)) ((x,q),q) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    have d := (c.fderiv (m := 1) contDiffAt_snd (by norm_num)).continuousAt
    apply mem_interior_iff_mem_nhds.mpr
    have z₁ : ‖Function.uncurry r (x,q)‖ < M := by simpa [Function.uncurry,z] using pm
    have z₂ : ‖fderiv ℝ (r (x,q).1) (x,q).2‖ < M := by simpa [z] using pm
    filter_upwards [(cr q).continuousAt.norm.eventually (gt_mem_nhds z₁),
      d.norm.eventually (gt_mem_nhds z₂)] with y h k
    exact ⟨h.le,k.le⟩
  obtain ⟨u,v,op,_,cu,cv,uv⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_Icc.prod isCompact_Icc : IsCompact angularCell) isOpen_interior ok
  filter_upwards [op.mem_nhds (cu rfl)] with a m
  exact fun q hq => interior_subset (uv (show (a,q) ∈ u ×ˢ v from ⟨m,cv hq⟩))

theorem evaluated_joint : ContDiff ℝ 2 (Function.uncurry evaluated) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp
    (f := fun (p : VectorModes × Plane) j => synthesis 18 (p.1 j) p.2)
  apply contDiff_pi.mpr
  exact fun j => (synthesis_joint (s := 18) (m := 2) (by norm_num)).comp (f := fun a : VectorModes × Plane => (a.1 j,a.2))
    (by fun_prop)


variable (i : CurvedFace) (l : ℝ) (F : SurfacePair →ₗ[ℝ] (Space → Space))

private def tracked (p : SurfacePair × VectorModes) (q : Plane) :=
  faceJac (fun z => i.toTestFace.map z + F p.1 (i.toTestFace.map z)) q •
    ((jac F p.1 (i.toTestFace.map q)).inverse (l • evaluated p.2 q))

private theorem tracked_area_smooth
    (sm : ContDiff ℝ 15 (fun p : SurfacePair × Space => F p.1 p.2))
    (p : SurfacePair × VectorModes) (q : Plane)
    (inv : (jac F p.1 (i.toTestFace.map q)).IsInvertible) :
    ContDiffAt ℝ 2 (fun x : (SurfacePair × VectorModes) × Plane => faceJac (fun z => i.toTestFace.map z + F x.1.1 (i.toTestFace.map z)) x.2) (p,q) := by
  let P := (SurfacePair × VectorModes) × Plane
  let K (x : P) (z : Plane) := i.toTestFace.map z + F x.1.1 (i.toTestFace.map z)
  have ck : ContDiff ℝ 15 (Function.uncurry K) :=
    (i.ak.contDiff.comp contDiff_snd).add
      (sm.comp (contDiff_fst.fst.fst.prodMk (i.ak.contDiff.comp contDiff_snd)))
  have d : ContDiff ℝ 2 (fun x : P => fderiv ℝ (K x) x.2) :=
    ck.fderiv contDiff_snd (by norm_num)
  have imm : Function.Injective (fderiv ℝ (K (p,q)) q) := by
    change Function.Injective (fderiv ℝ
      ((fun y => y + F p.1 y) ∘ i.toTestFace.map) q)
    have cf : ContDiff ℝ 15 (fun y => y + F p.1 y) :=
      contDiff_id.add (sm.comp (contDiff_const.prodMk contDiff_id))
    rw [fderiv_comp q (cf.differentiable (by norm_num) _)
      ((show ContDiff ℝ 1 i.toTestFace.map from i.ak.contDiff).differentiable one_ne_zero _)]
    exact inv.injective.comp (i.emb.immersion q)
  have a := d.clm_apply (contDiff_const (c := ((1,0) : Plane)))
  have b := d.clm_apply (contDiff_const (c := ((0,1) : Plane)))
  exact ((((a.inner ℝ a).mul (b.inner ℝ b)).sub ((a.inner ℝ b).pow 2)).contDiffAt.sqrt
    (surface_gram_pos imm).ne')

private theorem inverse_regular {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {j : P → Space →L[ℝ] Space} {u : P → Space} {x : P} (c : ContDiff ℝ 2 j)
    (d : ContDiff ℝ 2 u) (i : (j x).IsInvertible) :
    ContDiffAt ℝ 2 (fun y => (j y).inverse (u y)) x :=
  ((i.contDiffAt_map_inverse (n := 2)).comp x c.contDiffAt).clm_apply d.contDiffAt

private theorem tracked_jac (sm : ContDiff ℝ 15 (fun p : SurfacePair × Space => F p.1 p.2)) :
    ContDiff ℝ 2 (fun x : (SurfacePair × VectorModes) × Plane => jac F x.1.1 (i.toTestFace.map x.2)) := by
  have cj : ContDiff ℝ 2 (Function.uncurry (jac F)) := by
    have c : ContDiff ℝ 15 (Function.uncurry
        (fun p : SurfacePair × Space => fun y => y + F p.1 y)) :=
      contDiff_snd.add (sm.comp (contDiff_fst.fst.prodMk contDiff_snd))
    exact c.fderiv contDiff_snd (by norm_num)
  exact cj.comp (contDiff_fst.fst.prodMk (i.ak.contDiff.comp contDiff_snd))

private theorem joint_extend {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {g : V → Plane → Space}
    (c : ContDiff ℝ 2 (Function.uncurry g)) (l : ℝ) :
    ContDiff ℝ 2 (fun x : (U × V) × Plane => l • g x.1.2 x.2) := by
  have d : ContDiff ℝ 2 (fun x : (U × V) × Plane => g x.1.2 x.2) :=
    c.comp (contDiff_fst.snd.prodMk contDiff_snd)
  exact (contDiff_const (c := l)).smul d

private theorem tracked_v :
    ContDiff ℝ 2 (fun x : (SurfacePair × VectorModes) × Plane => l • evaluated x.1.2 x.2) := by
  exact joint_extend (U := SurfacePair) evaluated_joint l

private theorem tracked_smooth
    (sm : ContDiff ℝ 15 (fun p : SurfacePair × Space => F p.1 p.2))
    (p : SurfacePair × VectorModes) (q : Plane)
    (inv : (jac F p.1 (i.toTestFace.map q)).IsInvertible) :
    ContDiffAt ℝ 2 (Function.uncurry (tracked i l F)) (p,q) := by
  have ji := inverse_regular (x := (p,q)) (tracked_jac i F sm) (tracked_v l) inv
  exact (tracked_area_smooth i F sm p q inv).smul ji

private theorem tracked_zero (A : VectorModes) (q : Plane) :
    tracked i l F (0,A) q = i.area q • (l • evaluated A q) := by
  simp [tracked,jac_zero,CurvedFace.area]


private theorem triple (W N : Space) (a : ℝ) (u : ‖N‖ = 1) (o : ⟪W,N⟫ = 0) (p : 0 < a) :
    W = a • ((a⁻¹ * cross W N 0) • cross N (coordVec 0) +
      (a⁻¹ * cross W N 1) • cross N (coordVec 1) +
      (a⁻¹ * cross W N 2) • cross N (coordVec 2)) := by
  have e : cross W N 0 • cross N (coordVec 0) +
      cross W N 1 • cross N (coordVec 1) + cross W N 2 • cross N (coordVec 2) =
      ⟪N,N⟫ • W - ⟪W,N⟫ • N := by
    rw [PiLp.inner_apply N N]
    ext k
    fin_cases k <;> simp [coordVec,cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three] <;> ring
  simp only [smul_add,smul_smul,← mul_assoc,mul_inv_cancel₀ p.ne',one_mul]
  rw [e,o,real_inner_self_eq_norm_sq,u,one_pow,one_smul,zero_smul,sub_zero]

private def coeff (A : VectorModes) (k : Fin 3) (p : SurfacePair × VectorModes) (q : Plane) :=
  (i.area q ^ 2 * i.speed q)⁻¹ *
    cross (i.area q • (l • evaluated A q) - tracked i l F p q) (i.N q) k

private theorem area_mul_pos (q : Plane) : 0 < i.area q ^ 2 * i.speed q :=
  mul_pos (pow_pos (jac_positive i.toClockFace q) _) (i.pos.trans_le (i.le q))

private theorem coeff_smooth (A : VectorModes) (k : Fin 3)
    (sm : ContDiff ℝ 15 (fun p : SurfacePair × Space => F p.1 p.2))
    (p : SurfacePair × VectorModes) (q : Plane)
    (inv : (jac F p.1 (i.toTestFace.map q)).IsInvertible) :
    ContDiffAt ℝ 2 (Function.uncurry (coeff i l F A k)) (p,q) := by
  have a : ContDiff ℝ 2 (fun z : Plane => i.area z • (l • evaluated A z)) :=
    i.area_smooth.smul ((contDiff_const (c := l)).smul (evaluated_two A))
  have b : ContDiff ℝ 2 (fun z : Plane => (i.area z ^ 2 * i.speed z)⁻¹) :=
    ((i.area_smooth.pow 2).mul i.an.contDiff).inv (fun z => (area_mul_pos i z).ne')
  have c := (a.comp contDiff_snd).contDiffAt.sub (tracked_smooth i l F sm p q inv)
  have d := (crossBilinear.contDiff.contDiffAt.comp (p,q) c).clm_apply
    (i.normal_analytic.contDiff.comp contDiff_snd).contDiffAt
  exact (b.comp contDiff_snd).contDiffAt.mul
    ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp (p,q) d)

private theorem coeff_periodic (A : VectorModes) (k : Fin 3)
    (p : SurfacePair × VectorModes) : Periodic (coeff i l F A k p) := by
  have aux (d : Plane) (per : ∀ q, i.toTestFace.map (q+d) = i.toTestFace.map q)
      (q : Plane) : coeff i l F A k p (q+d) = coeff i l F A k p q := by
    have ev (B : VectorModes) : evaluated B (q+d) = evaluated B q := by
      ext j
      exact i.descends (synthesis_periodic (s := 18) (B j)).first
        (synthesis_periodic (s := 18) (B j)).second _ _ (per q)
    have tr (z : Plane) : i.toTestFace.map (z+d) + F p.1 (i.toTestFace.map (z+d)) =
        i.toTestFace.map z + F p.1 (i.toTestFace.map z) := by rw [per]
    simp only [coeff,tracked,CurvedFace.area,jac_per per q,clock_periods i.vel d per q,
      ev,jac_per (K := fun z => i.toTestFace.map z + F p.1 (i.toTestFace.map z)) tr q,
      per q,i.per d per q]
  exact ⟨fun x y => by simpa using aux _ i.emb.periodicTorus.torusMap_add_θ (x,y),
    fun x y => by simpa using aux _ i.emb.periodicTorus.torusMap_add_φ (x,y)⟩


def SmallPiola (Ψ : Space ≃ₜ Space) (i : CurvedFace) (l : ℝ)
    (X : Space → Space) (A : VectorModes) (M : ℝ) : Prop :=
  (∀ q, ∃ v, fderiv ℝ (movedPoint Ψ i) q v = l • evaluated A q) →
    i.SmallTangential (fun q => i.area q • (l • X (i.toTestFace.map q)) -
      piolaTrace Ψ i (l • evaluated A) q) M

private theorem tan_piola (Ψ : Space ≃ₜ Space) (reg : RegularMove Ψ)
    (B : VectorModes)
    (tan : ∀ q, ∃ v, fderiv ℝ (movedPoint Ψ i) q v = l • evaluated B q)
    (q : Plane) : ⟪piolaTrace Ψ i (l • evaluated B) q,i.N q⟫ = 0 := by
  obtain ⟨v,ev⟩ := tan q
  change fderiv ℝ (Ψ ∘ i.toTestFace.map) q v = _ at ev
  rw [fderiv_comp q (reg.smooth.differentiable (by norm_num) _)
    ((show ContDiff ℝ 1 i.toTestFace.map from i.ak.contDiff).differentiable one_ne_zero _),
    ContinuousLinearMap.comp_apply] at ev
  rw [piolaTrace,Pi.smul_apply,← ev,(reg.invert _).inverse_apply_self,
    real_inner_smul_left,i.normal,mul_zero]

theorem small_piola
    (sm : ContDiff ℝ 15 (fun p : SurfacePair × Space => F p.1 p.2))
    {M : ℝ} (pm : 0 < M) {X : Space → Space} (A : VectorModes)
    (ref : ∀ q, evaluated A q = X (i.toTestFace.map q))
    (tan : ∀ q, ∃ v, fderiv ℝ i.toTestFace.map q v = X (i.toTestFace.map q)) :
    ∀ᶠ p in 𝓝 ((0 : SurfacePair),A), ∀ Ψ : Space ≃ₜ Space, RegularMove Ψ →
      (∀ y, Ψ y = y + F p.1 y) → SmallPiola Ψ i l X p.2 M := by
  have h (k : Fin 3) := label_uniform (p := ((0 : SurfacePair),A)) (coeff i l F A k)
    (fun q => coeff_smooth i l F A k sm _ _ (by
      rw [jac_zero]
      exact ⟨ContinuousLinearEquiv.refl ℝ Space,rfl⟩))
    (by funext q; simp [coeff,tracked_zero,cross,crossProduct]) pm
  filter_upwards [eventually_all.mpr h] with p small
  intro Ψ reg mov t
  have eq : ⇑Ψ = fun y => y + F p.1 y := funext mov
  have inv (q : Plane) : (jac F p.1 (i.toTestFace.map q)).IsInvertible := by
    rw [jac,← eq]
    exact reg.invert _
  refine ⟨fun k => coeff i l F A k p,fun k => ⟨?_,coeff_periodic i l F A k p,small k⟩,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro q
    exact (coeff_smooth i l F A k sm p q (inv q)).comp
      (f := fun z => (p,z)) q (contDiffAt_const.prodMk contDiffAt_id)
  intro q
  have tr : tracked i l F p q = piolaTrace Ψ i (l • evaluated p.2) q := by
    unfold tracked piolaTrace jac movedPoint
    rw [eq]; rfl
  simp only [coeff,ref,tr]
  apply triple _ _ _ (i.unit q) _ (area_mul_pos i q)
  obtain ⟨v,e⟩ := tan q
  rw [inner_sub_left,tan_piola i l Ψ reg p.2 t,← e,
    real_inner_smul_left,real_inner_smul_left,i.normal,mul_zero,mul_zero,sub_zero]

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

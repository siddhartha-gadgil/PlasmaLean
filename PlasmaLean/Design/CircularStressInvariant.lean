/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCollarConstruction
public import PlasmaLean.Design.CircularGlobalODE


/-! # Tangent vector fields preserve the torus and its core -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Stress

open Filter Topology Fields Forms Real Set

open scoped RealInnerProductSpace
open PhaseData

variable {R z : ℝ → ℝ → ℝ} {W : Space → Space}

private theorem tangent_smooth (emb : EmbeddedTorus R z) (hw : ContDiff ℝ 1 W)
    {V : Plane → Plane}
    (tan : ∀ x, fderiv ℝ (torusMap R z) x (V x) = W (torusMap R z x)) :
    ContDiff ℝ 1 V := by
  let K := torusMap R z
  let A := fun x => fderiv ℝ K x (1,0)
  let B := fun x => fderiv ℝ K x (0,1)
  let a := fun x => ⟪A x,A x⟫
  let b := fun x => ⟪A x,B x⟫
  let c := fun x => ⟪B x,B x⟫
  let u := fun x => ⟪W (K x),A x⟫
  let v := fun x => ⟪W (K x),B x⟫
  let D := fun x => a x*c x-b x^2
  have nz (x) : D x ≠ 0 := (surface_gram_pos (emb.immersion x)).ne'
  have solve : V = fun x => ((c x*u x - b x*v x)/D x,(a x*v x - b x*u x)/D x) := by
    funext x
    have eq : W (K x) = (V x).1 • A x + (V x).2 • B x := by
      unfold A B K
      rw [← tan,← map_smul,← map_smul,← map_add]
      simp
    apply Prod.ext <;> simp only [u,v,eq,inner_add_left,real_inner_smul_left,
      real_inner_comm (A x) (B x)] <;> apply (eq_div_iff (nz x)).mpr <;>
      unfold D a b c <;> ring
  have dk : ContDiff ℝ 2 K := emb.contDiff_torusMap
  have d := dk.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)
  have ca : ContDiff ℝ 1 A := d.clm_apply contDiff_const
  have cb : ContDiff ℝ 1 B := d.clm_apply contDiff_const
  have cw := hw.comp (dk.of_le (by norm_num))
  have da := ca.inner ℝ ca
  have db := ca.inner ℝ cb
  have dc := cb.inner ℝ cb
  have dd := (da.mul dc).sub (db.pow 2)
  have du := cw.inner ℝ ca
  have dv := cw.inner ℝ cb
  rw [solve]
  exact (((dc.mul du).sub (db.mul dv)).div dd nz).prodMk
    (((da.mul dv).sub (db.mul du)).div dd nz)

theorem core_image (emb : EmbeddedTorus R z) (hw : ContDiff ℝ 1 W)
    (tan : ∀ x, ∃ v, fderiv ℝ (torusMap R z) x v = W (torusMap R z x))
    {φ : ℝ → Space → Space} (start : ∀ x, φ 0 x = x)
    (ode : ∀ x t, HasDerivAt (fun u => φ u x) (W (φ t x)) t)
    (bij : ∀ t, Function.Bijective (φ t)) (t : ℝ) :
    φ t '' core R z = core R z := by
  choose V lift using tan
  have cv := tangent_smooth emb hw lift
  let K := torusMap R z
  have per (a : Plane) (h : ∀ x, K (x+a) = K x) (x) : V (x+a) = V x := by
    apply emb.immersion x
    have fd : fderiv ℝ K (x+a) = fderiv ℝ K x := by
      rw [← fderiv_comp_add_right,funext h]
    change fderiv ℝ K x _ = fderiv ℝ K x _
    rw [← fd,lift,fd,lift]
    exact congrArg W (h x)
  have pa := per (2*π,0) emb.periodicTorus.torusMap_add_θ
  have pu := per (0,2*π) emb.periodicTorus.torusMap_add_φ
  have ck : IsCompact (range V) := by
    let _ : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
    rw [← range_torusLift pa pu]
    exact isCompact_range (continuous_torusLift pa pu cv.continuous)
  obtain ⟨M,b⟩ := ck.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨ψ,init,ds,sur⟩ := GlobalODE.flow cv (K := 0) (C := M)
    (fun x => by simpa using b _ (mem_range_self x))
  have on (x : Plane) : (fun s => φ s (K x)) = fun s => K (ψ s x) := by
    have d (s) : HasDerivAt (fun u => K (ψ u x)) (W (K (ψ s x))) s := by
      rw [← lift]
      exact ((emb.contDiff_torusMap.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt
        _ (ds x s)
    exact GlobalODE.unique hw (ode (K x)) d (by simp [start,init])
  have avoid (x : Space) (s : ℝ) : φ s x ∈ range K ↔ x ∈ range K := by
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨w,rfl⟩ := (sur s).2 y
      exact ⟨w,(bij s).1 ((congrFun (on w) s).trans hy)⟩
    · rintro ⟨y,rfl⟩
      exact ⟨ψ s y,(congrFun (on y) s).symm⟩
  have travel (x : Space) (hx : x ∉ range K) : JoinedIn (range K)ᶜ x (φ t x) := by
    have join := (convex_univ : Convex ℝ (univ : Set ℝ)).isPathConnected
      univ_nonempty |>.joinedIn 0 trivial t trivial
    have c : Continuous (fun s => φ s x) :=
      continuous_iff_continuousAt.mpr fun s => (ode x s).continuousAt
    have j := join.map c.continuousOn
    rw [start] at j
    exact j.mono (image_subset_iff.mpr fun s _ => mt (avoid x s).mp hx)
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact JoinedIn.trans hx (travel x (pathComponentIn_subset hx))
  · intro y hy
    obtain ⟨x,rfl⟩ := (bij t).2 y
    refine ⟨x,JoinedIn.trans hy (travel x ?_).symm,rfl⟩
    exact mt (avoid x t).mpr (pathComponentIn_subset hy)

end PlasmaLean.Circular.Construction.Flow.Stress

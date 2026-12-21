/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularStraightening
public import PlasmaLean.Design.CircularQuadraticCentralizer

/-! # Individual obstruction to linearization through cubic order -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p q : Poly}

theorem Normalizes.unique {g : Flow p (2*π)} {f : Flow q (2*π)}
    {Q R H J C D : Plane → Plane} (hg : g.Normalizes Q H C) (hf : f.Normalizes R J D)
    (h : ∀ z : Plane, ∃ w, Tendsto (fun e => (e^3)⁻¹ • (f.turn z e - g.turn z e))
      (𝓝[≠] 0) (𝓝 w)) : Q = R := by
  apply sub_eq_zero.mp
  apply quadratic_centralizer
  · intro z
    simp only [Pi.sub_apply]
    rw [hg.1 z,hf.1 z]
    module
  intro z
  obtain ⟨w,hw⟩ := h z
  have hi : Tendsto (fun e : ℝ => e) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have a := coordinate_second hg.1 hg.2.1 hg.2.2.1 z _ (g.turn_limit z) (hg.2.2.2 z)
  have b := coordinate_second hf.1 hf.2.1 hf.2.2.1 z _ (f.turn_limit z) (hf.2.2.2 z)
  have t := (hi.smul hw).add a
  rw [zero_smul,zero_add] at t
  have eq : monodromy (Q z) - Q (monodromy z) = monodromy (R z) - R (monodromy z) := by
    refine tendsto_nhds_unique (t.congr' ?_) b
    filter_upwards [self_mem_nhdsWithin] with e he
    change e ≠ 0 at he
    rw [smul_smul,show e * (e^3)⁻¹ = (e^2)⁻¹ by field_simp,← smul_add]
    congr 1
    abel
  simp only [Pi.sub_apply]
  rw [sub_eq_add_neg (Q z),← neg_one_smul ℝ (R z),monodromy_add,monodromy_smul,
    neg_one_smul,← sub_eq_add_neg]
  have d := sub_eq_iff_eq_add.mp eq
  rw [d]
  abel

theorem angularMean_sub (A B : ℝ) {C D : Plane → Plane} (hc : Continuous C)
    (hd : Continuous D) : angularMean A B (D-C) = angularMean A B D - angularMean A B C := by
  let F := fun (H : Plane → Plane) (α : ℝ) =>
    pairing (ellipseX A α) (ellipseY B α) (H (ellipse A B α))
  have c (H : Plane → Plane) (h : Continuous H) : Continuous (F H) := by
    unfold F pairing ellipse ellipseX ellipseY X Y Rotation.u Rotation.v
    fun_prop
  have e (α : ℝ) : F (D-C) α = F D α - F C α := by
    simp only [F,pairing,Pi.sub_apply,Prod.fst_sub,Prod.snd_sub]
    ring
  unfold angularMean
  change (∫ α in (0:ℝ)..2*π, F (D-C) α) / _ = _
  simp_rw [e]
  rw [intervalIntegral.integral_sub ((c D hd).intervalIntegrable _ _)
    ((c C hc).intervalIntegrable _ _),sub_div]

/-- The difference of angular coefficients is independent of the two
normalizing coordinate changes and of both fifth-degree programs. -/
theorem normalized_slope (g : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p)
    (k l : ℝ) (b c : Program) (f : Flow (p + Control.tail k b) (2*π))
    (r : Flow (p + Control.tail l c) (2*π))
    (A B : ℝ) (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B)
    (hd : A^2-B^2=4*(5/2)/omega) {Q R H J C D : Plane → Plane}
    (hs : r.Normalizes Q H C) (hj : f.Normalizes R J D)
    (cc : Continuous C) (cd : Continuous D) :
    angularMean A B D - angularMean A B C = (k-l) * magneticSlope (5/2) omega := by
  have h (z : Plane) : ∃ w, Tendsto (fun e => (e^3)⁻¹ • (f.turn z e - r.turn z e))
      (𝓝[≠] 0) (𝓝 w) := by
    obtain ⟨u,hu⟩ := g.cubic_response hh hp k b f z.1 z.2
    obtain ⟨v,hv⟩ := g.cubic_response hh hp l c r z.1 z.2
    refine ⟨u-v,(hu.sub hv).congr' ?_⟩
    filter_upwards with e
    rw [← smul_sub,sub_sub_sub_cancel_right]
    rfl
  have e := hs.unique hj h
  subst R
  have eq := r.moment_identity f A B ha hb (H-J) (hs.2.1.sub hj.2.1) (D-C) (cd.sub cc)
    (fun z => by
      obtain ⟨w,hw⟩ := h z
      exact hs.cubic hj z w hw)
  rw [g.relative_moment hh hp k l b c f r A B ha hb hd,angularMean_sub A B cc cd] at eq
  exact eq.symm

/-- A single amplitude works simultaneously for every fifth-degree
program and every choice of local flow realizing the field. -/
theorem choose_amplitude (g : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p)
    (A B : ℝ) (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B)
    (hd : A^2-B^2=4*(5/2)/omega) :
    ∃ k : ℝ, (k = 0 ∨ k = 1) ∧ ∀ (b : Program) (f : Flow (p + Control.tail k b) (2*π)),
      ¬ f.ZeroMean A B := by
  by_cases h : ∃ (b : Program) (r : Flow (p + Control.tail 0 b) (2*π)), r.ZeroMean A B
  · obtain ⟨c,r,hr⟩ := h
    refine ⟨1,Or.inr rfl,?_⟩
    rintro b f ⟨R,J,D,hj,cd,zd⟩
    obtain ⟨Q,H,C,hs,cc,zc⟩ := hr
    have h := g.normalized_slope hh hp 1 0 b c f r A B ha hb hd hs hj cc cd
    rw [zd,zc,sub_zero,sub_zero,one_mul] at h
    exact (show 0 < magneticSlope (5/2) omega by unfold magneticSlope omega; positivity).ne h
  exact ⟨0,Or.inl rfl,fun b f hf => h ⟨b,f,hf⟩⟩

end PlasmaLean.Circular.Construction.Flow

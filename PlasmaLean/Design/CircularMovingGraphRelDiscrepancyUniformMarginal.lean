/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyUniformRecenter

/-! # Single species law at arbitrary centers with common constants -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet Discrepancy.Comparison Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

open Sample Spatial
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    {φ χ : Weight}

def Observed (q m : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) {rate : Fin 6 → ℝ → ℝ}
    (h : ∀ i, Measurable (rate i)) (A T ρ M N : ℝ) (X : Set Space)
    (Y : Fin 6 → Spacetime → Space → ℝ) :=
  ∃ (a₀ : Space) (δ P R : ℝ) (G : ℝ → Cell → Cell) (a : Source q T ρ M N P G)
      (k : MaxwellGroup.Kernel) (p : 0 ≤ T) (D : Flight.Field)
      (x₀ : Total) (u₀ : MaxwellGroup.State) (u : History T) (f : ℝ → Total),
      Pulse a h m pm k p D δ R x₀ u₀ u f ∧ 0 < δ ∧
      (∀ t ∈ Icc 0 T, ∀ y : Space, y-a₀ ∈ X → ‖(E k p u).val t y‖ ≤ A ∧ ‖(B k p D u).val t y‖ ≤ A) ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 T), At a₀ (f t) (read Y t)

def marginal (χ : Weight) (w : Space → ℝ) (η : ℝ → ℝ)
    (Y : Spacetime → Space → ℝ) (i : Fin 6) (z : Base) :=
  (∫ p, |Y (stamp z) p - χ i (z.2,z.1,p)| * w p) * η z.2

theorem marginal_meas {w : Space → ℝ} {η : ℝ → ℝ} {Y : Spacetime → Space → ℝ}
    (i : Fin 6) (c : Continuous (χ i)) (mw : Measurable w) (e : Measurable η)
    (y : Measurable (Function.uncurry Y)) : Measurable (marginal χ w η Y i) := by
  have m : Measurable (fun z : Base × Space =>
      |Y (stamp z.1) z.2 - χ i (z.1.2,z.1.1,z.2)| * w z.2) :=
    ((y.comp ((stamp.measurable.comp measurable_fst).prodMk measurable_snd)).sub
      (c.measurable.comp (by fun_prop : Measurable (fun z : Base × Space =>
        (z.1.2,z.1.1,z.2))))).norm.mul (mw.comp measurable_snd)
  exact m.stronglyMeasurable.integral_prod_right'.measurable.mul (e.comp measurable_snd)

theorem marginal_cone (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (A T ρ M N : ℝ)
    (c : ∀ i, ContDiff ℝ 2 (χ i)) (s : ∀ i, HasCompactSupport (χ i))
    {X : Set Space} (cp : IsCompact X)
    {L ε : ℝ} (pe : 0 < ε) (b : Sample.Singular L rate)
    (h : ∀ i, Measurable (rate i))

    (i : Fin 6) {w : Space → ℝ} (hw : ContDiff ℝ 1 w)
    (kw : HasCompactSupport w) (pw : ∀ p, 0 ≤ w p)
    (rw : ∀ x y, ‖x‖ = ‖y‖ → w x = w y)
    (ann : ∀ z ∈ tsupport w, ε ≤ ‖z‖ ∧ ‖z‖ ≤ L)
    {v : ℝ} (sub : ∀ p : Space, ‖p‖ ≤ L → ‖Average.V (m i) p‖ ≤ v)
    {η : ℝ → ℝ} (e : ContDiff ℝ 1 η) (pos : ∀ s, 0 ≤ η s) (zero : η 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Y : Fin 6 → Spacetime → Space → ℝ},
      Observed q m pm h A T ρ M N X Y → Measurable (Function.uncurry (Y i)) →
      ∀ x, closedBall x T ⊆ X → ∃ (U : Base → ℝ) (F : Base → Space) (J : Base → ℝ),
        Inputs x T v U F 0 J ∧ (∀ᵐ z ∂cylinder x T, |J z| ≤ C) ∧
          U =ᵐ[cylinder x T] marginal χ w η (Y i) i := by
  have eq (j) : single i w j = if j = i then w else 0 := by
    ext p
    simp [single,Rel.Kernel.Local.Reaction.place,ite_apply]
  have u (j) (p) (a : p ∈ tsupport (single i w j)) : ε ≤ ‖p‖ ∧ ‖p‖ ≤ L := by
    rw [eq] at a
    split at a
    · exact ann p a
    simp at a
  have z (y) (a : mass (single i w) y ≠ 0) : ‖speed m y‖ ≤ v := by
    obtain ⟨j,p⟩ := y
    change single i w j p ≠ 0 at a
    have l := (u j p (subset_tsupport _ a)).2
    rw [eq] at a
    split at a
    · subst j; exact sub p l
    exact (a rfl).elim
  obtain ⟨C,p,g⟩ := shifted_cone pm q A T ρ M N c s cp pe b h
    (w:=single i w) (fun j => by rw [eq]; split; exact hw; exact contDiff_const)
    (fun j => by rw [eq]; split; exact kw; exact HasCompactSupport.zero)
    (fun j y => by rw [eq]; split; exact pw y; exact le_rfl)
    (fun j y x hx => by rw [eq]; split; exact rw y x hx; rfl) u z e pos zero
  refine ⟨C,p,?_⟩
  rintro Y ⟨a₀,δ,P,R,G,a,k,p,D,x₀,u₀,u,f,r,pd,bd,rep⟩ my x hx
  obtain ⟨U,F,J,massEq,loc⟩ := g a₀ r pd bd
  have h := loc (x+a₀) (fun y hy => hx (by
    rw [mem_closedBall,dist_eq_norm,sub_sub,add_comm a₀]
    rw [mem_closedBall,dist_eq_norm] at hy
    exact hy))
  obtain ⟨j,l⟩ := recenter h.1 h.2
  refine ⟨_,_,_,j,l,roll_ae (measurableSet_eq_fun j.density
    (marginal_meas i (c i).continuous hw.continuous.measurable e.continuous.measurable my)) ?_⟩
  filter_upwards [massEq,rep] with t mt rt
  filter_upwards [(measurePreserving_add_right volume a₀).quasiMeasurePreserving.ae mt,rt]
    with y hy ry
  exact hy.trans (congrArg (· * η t) (single_eval (χ:=χ) (w:=w) (F:=Y) (t:=t) (y:=y) (ry i)))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform

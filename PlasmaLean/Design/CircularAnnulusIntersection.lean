/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularScaledIntersection
public import PlasmaLean.Theory.Circular.RadialGraph

/-! # Intersection and derivative bounds on compact annuli -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly} {A B τ : ℝ}

/-- Both polar errors have a common bound including derivatives with respect
to the signed scale. The dot product fixes the local branch of the angle. -/
theorem MagneticTwist.annulus_intersection {g : Flow p (2*π)} (h : g.MagneticTwist A B τ)
    (hh : IsHarmonic p) (hp : Seed.Fits p) (hA : 0 < A) (hB : 0 < B)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B) (hd : A^2-B^2=4*(5/2)/omega) :
    ∃ (e : OpenPartialHomeomorph Plane Plane) (R : ℝ × Plane → Plane)
      (P Q : ℝ × Plane → ℝ), (0:Plane) ∈ e.source ∧ e 0 = 0 ∧
      (∀ n : ℕ, ContDiff ℝ n (e : Plane → Plane)) ∧
      HasStrictFDerivAt (e : Plane → Plane) (ContinuousLinearMap.id ℝ Plane) 0 ∧
      AnalyticAt ℝ (e : Plane → Plane) 0 ∧
      ∀ (S : Set Plane), IsCompact S → (∀ z ∈ S, 0 < energy A B z) →
      ∀ n : ℕ, ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      (∀ s ∈ Icc (-δ) δ, s ≠ 0 → ∀ K : Set Plane, SectionRegion K → frontier K ⊆ S →
        ∃ z ∈ frontier K, scaledImage A B τ R (s,z) ∈ frontier K) ∧
      ∀ w ∈ Icc (-δ) δ ×ˢ S,
        let Y := scaledImage A B τ R w
        let F := fun u => (R u,P u,Q u)
        (w.1 • w.2 ∈ e.target ∧ g.returnMap (e.symm (w.1 • w.2)) ∈ e.source ∧
          e (g.returnMap (e.symm (w.1 • w.2))) = w.1 • Y ∧
          0 < ellipseDot A B (monodromy w.2) Y ∧
          energy A B Y = energy A B w.2 + w.1^3 * P w ∧
          angle A B (monodromy w.2) Y = w.1^2 * (τ * energy A B w.2) + w.1^3 * Q w) ∧
        ContDiffAt ℝ n F w ∧ ∀ j : ℕ, j ≤ n → ‖iteratedFDeriv ℝ j F w‖ ≤ C := by
  obtain ⟨e,R,P,Q,src,h0,ce,d,ae,all⟩ := h.annulus hh hp hA hB ha hb hd
  refine ⟨e,R,P,Q,src,h0,ce,d,ae,?_⟩
  intro S hs pos n
  obtain ⟨δ,C,hd',hc,est⟩ := all S hs pos n
  obtain ⟨N,b⟩ := hs.exists_bound_of_continuousOn (f := fun z : Plane => z) continuous_id.continuousOn
  let M := |N|+1
  have hm : 0 < M := by unfold M; positivity
  have hit := g.scaled_intersection hh hp e src h0 _ (isCompact_closedBall 0 M)
  rw [eventually_nhdsWithin_iff] at hit
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hit
  rw [Real.closedBall_eq_Icc,zero_sub,zero_add] at sub
  have inc : Icc (-(min δ r)) (min δ r) ⊆ Icc (-δ) δ :=
    Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  refine ⟨min δ r,C,lt_min hd' hr,hc,?_,fun w hw => est w ⟨inc hw.1,hw.2⟩⟩
  intro s hs' hn K hk sk
  have sr : s ∈ Icc (-r) r :=
    Icc_subset_Icc (neg_le_neg (min_le_right _ _)) (min_le_right _ _) hs'
  have small := region_bound hk hm (fun z hz => (b z (sk hz)).trans ((le_abs_self N).trans (le_add_of_nonneg_right zero_le_one)))
  exact sub sr hn K small hk (fun z => scaledImage A B τ R (s,z))
    (fun z hz => (est (s,z) ⟨inc hs',sk hz⟩).1.2.2.1)

/-- In particular the intersection predicate detects every continuous radial
graph in the compact annulus, including graphs chosen after the scale. -/
theorem graph_intersection {S : Set Plane} {Y : Plane → Plane}
    (hit : ∀ K : Set Plane, SectionRegion K → frontier K ⊆ S →
      ∃ z ∈ frontier K, Y z ∈ frontier K)
    {ρ : Plane → ℝ} {m M : ℝ} (hm : 0 < m) (bounds : ∀ z, m ≤ ρ z ∧ ρ z ≤ M)
    (hc : ContinuousOn ρ {0}ᶜ)
    (scale : ∀ a : ℝ, 0 < a → ∀ z, z ≠ 0 → ρ (a • z) = ρ z)
    (inside : ∀ z, ‖z‖ = ρ z → z ∈ S) :
    ∃ z, ‖z‖ = ρ z ∧ ‖Y z‖ = ρ (Y z) := by
  obtain ⟨hk,fr⟩ := radial_graph hm bounds hc scale
  have h := hit _ hk (by rw [fr]; exact fun z hz => inside z hz)
  rw [fr] at h
  exact h

end PlasmaLean.Circular.Construction.Flow

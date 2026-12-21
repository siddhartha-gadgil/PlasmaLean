/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTwistLift
public import PlasmaLean.Design.CircularPolarGraph
public import PlasmaLean.Design.CircularPolarUnique

/-! # The periodic small-twist form of the actual return -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly} {A B τ : ℝ}

/-- Intersection for every continuous periodic graph on the action strip. -/
def MeetsGraphs (l u : ℝ) (T : Plane → Plane) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → Function.Periodic f (2*π) → (∀ α, f α ∈ Icc l u) →
    ∃ α, (T (α,f α)).2 = f (T (α,f α)).1

/-- The lift is valid for all real angular representatives, even at the seam. -/
def Represents (g : Flow p (2*π)) (e : OpenPartialHomeomorph Plane Plane)
    (A B s l u : ℝ) (T : Plane → Plane) : Prop :=
  ∀ x : Plane, x.2 ∈ Icc l u →
    let z := s • polarPoint A B x
    z ∈ e.target ∧ g.returnMap (e.symm z) ∈ e.source ∧ 0 < (T x).2 ∧
      e (g.returnMap (e.symm z)) = s • polarPoint A B (T x)

theorem MagneticTwist.strip_smooth {g : Flow p (2*π)} (h : g.MagneticTwist A B τ)
    (hh : IsHarmonic p) (hp : Seed.Fits p) (hA : 0 < A) (hB : 0 < B)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B) (hd : A^2-B^2=4*(5/2)/omega)
    {l : ℝ} (hl : 0 < l) (u : ℝ) :
    ∃ (e : OpenPartialHomeomorph Plane Plane) (D : ℝ × Plane → Plane),
      (0:Plane) ∈ e.source ∧ e 0 = 0 ∧
      (∀ n : ℕ, ContDiff ℝ n (e : Plane → Plane)) ∧
      HasStrictFDerivAt (e : Plane → Plane) (ContinuousLinearMap.id ℝ Plane) 0 ∧
      AnalyticAt ℝ (e : Plane → Plane) 0 ∧
      (∀ s : ℝ, ∀ x : Plane, D (s,(x.1+2*π,x.2)) = D (s,x)) ∧
      (∀ n : ℕ, ∀ x : Plane, x.2 ∈ Icc l u → ContDiffAt ℝ n D (0,x)) ∧
      ∀ᶠ s : ℝ in 𝓝[≠] 0,
        let T := twistStep τ s (fun z => s • D (s,z))
        g.Represents e A B s l u T ∧ MeetsGraphs l u T := by
  obtain ⟨e,R,P,Q,src,h0,ce,d,ae,all⟩ := h.annulus_intersection hh hp hA hB ha hb hd
  have hab := axes_product hA hB ha hb hd
  let S := polarPoint A B '' (Icc 0 (2*π) ×ˢ Icc l u)
  have cs : IsCompact S := (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    (fun x hx => (polar_smooth A B x (hl.trans_le hx.2.1) 0).continuousAt.continuousWithinAt)
  have pos : ∀ z ∈ S, 0 < energy A B z := by
    rintro _ ⟨x,hx,rfl⟩
    have p := hl.trans_le hx.2.1
    rwa [polar_energy hA hB hab x p]
  have mem (x : Plane) (hx : x.2 ∈ Icc l u) : polarPoint A B x ∈ S := by
    obtain ⟨β,hβ,eq⟩ := polar_range A B x.1 x.2
    exact ⟨(β,x.2),⟨hβ,hx⟩,eq.symm⟩
  refine ⟨e,liftError A B P Q,src,h0,ce,d,ae,lift_period A B P Q,?_,?_⟩
  · intro n x hx
    obtain ⟨δ,_,hp,_,_,est⟩ := all S cs pos n
    exact lift_smooth x (hl.trans_le hx.1)
      (est (0,polarPoint A B x) ⟨⟨neg_nonpos.mpr hp.le,hp.le⟩,mem x hx⟩).2.1
  obtain ⟨δ,_,hp',_,hit,est⟩ := all S cs pos 0
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (neg_lt_zero.mpr hp') hp'),
    self_mem_nhdsWithin] with s hs hn
  let T := twistStep τ s (fun z => s • liftError A B P Q (s,z))
  let Y := fun z => scaledImage A B τ R (s,z)
  have ev (x : Plane) (hx : x.2 ∈ Icc l u) :
      0 < (T x).2 ∧ Y (polarPoint A B x) = polarPoint A B (T x) := by
    obtain ⟨_,_,_,dot,ene,ang⟩ := (est (s,polarPoint A B x) ⟨hs,mem x hx⟩).1
    exact lift_step (τ := τ) hA hB hab ha hb P Q s x _ (hl.trans_le hx.1) dot ene ang
  constructor
  · intro x hx
    obtain ⟨ht,hr,eq,_⟩ := (est (s,polarPoint A B x) ⟨hs,mem x hx⟩).1
    exact ⟨ht,hr,(ev x hx).1,eq.trans (congrArg (s • ·) (ev x hx).2)⟩
  · intro f cf per bounds
    obtain ⟨K,hk,fr⟩ := polar_graph hA hB hab hl cf per bounds
    have sub : frontier K ⊆ S := by
      rw [fr]
      rintro _ ⟨α,rfl⟩
      exact mem (α,f α) (bounds α)
    obtain ⟨z,hz,hy⟩ := hit s hs hn K hk sub
    rw [fr] at hz hy
    obtain ⟨α,rfl⟩ := hz
    obtain ⟨β,hβ⟩ := hy
    obtain ⟨tv,eq⟩ := ev (α,f α) (bounds α)
    exact ⟨α,polar_unique hA hB hab per tv (hl.trans_le (bounds β).1) (eq.symm.trans hβ.symm)⟩

theorem MagneticTwist.strip {g : Flow p (2*π)} (h : g.MagneticTwist A B τ)
    (hh : IsHarmonic p) (hp : Seed.Fits p) (hA : 0 < A) (hB : 0 < B)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B) (hd : A^2-B^2=4*(5/2)/omega)
    {l : ℝ} (hl : 0 < l) (u : ℝ) :
    ∃ (e : OpenPartialHomeomorph Plane Plane) (D : ℝ × Plane → Plane),
      (0:Plane) ∈ e.source ∧ e 0 = 0 ∧
      (∀ s : ℝ, ∀ x : Plane, D (s,(x.1+2*π,x.2)) = D (s,x)) ∧
      (∀ n : ℕ, ∀ x : Plane, x.2 ∈ Icc l u → ContDiffAt ℝ n D (0,x)) ∧
      ∀ᶠ s : ℝ in 𝓝[≠] 0,
        let T := twistStep τ s (fun z => s • D (s,z))
        g.Represents e A B s l u T ∧ MeetsGraphs l u T := by
  obtain ⟨e,D,src,h0,_,_,_,rest⟩ := h.strip_smooth hh hp hA hB ha hb hd hl u
  exact ⟨e,D,src,h0,rest⟩

end PlasmaLean.Circular.Construction.Flow

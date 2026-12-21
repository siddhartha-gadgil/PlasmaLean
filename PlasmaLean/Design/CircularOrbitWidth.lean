/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularThermalConstruction

/-! # Radial widths of all drifting orbits in a thermal window -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.PhaseData
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Kinetic.GCLittlejohn Kinetic.VacuumLittlejohnLocal Contract Fields
open scoped RealInnerProductSpace
local notation "State" => Euclid3 × ℝ
variable {p : Poly}

variable {g : Flow p π} {θ : ℝ} (D : PhaseData g θ)

/-- All radii reached by partial solutions ending in the observation interval. -/
def reached (s : BandSpec) (B : Euclid3 → Euclid3) (b : GCBirth) (I : Set ℝ) : Set ℝ :=
  {a | ∃ t ∈ I, ∃ z, GCBirthOrbitOn B s.m s.q b z t ∧
    a = Metric.infDist (z t).1 mirrorAxis}

/-- Pointwise confinement, including births of measure zero. Every subinterval
has a nonempty bounded spread of radii when the interval is nonempty. -/
def WidthBound (s : BandSpec) (B : Euclid3 → Euclid3) (w : ℝ) : Prop :=
  ∀ b ∈ s.reference B, (∃ z, GCBirthOrbitOn B s.m s.q b z s.horizon) ∧
    ∀ I : Set ℝ, I.Nonempty → I ⊆ Icc 0 s.horizon →
      let S := reached s B b I
      S.Nonempty ∧ S ⊆ Ico 0 w ∧ Bornology.IsBounded S ∧ Metric.diam S ≤ w

theorem width_of_tube {s : BandSpec} {L w : ℝ} (hl : 0 < L)
    (hh : IsHarmonic p) (hw : 0 < w)
    (all : ∀ b ∈ s.reference (L • target p), ∃ a, b = rescaleBirth L a ∧
      TubeOrbit p s.m (L*s.q) w s.horizon a) : WidthBound s (L • target p) w := by
  intro b hb
  obtain ⟨a,rfl,h⟩ := all b hb
  obtain ⟨z,hz,_⟩ := id h
  have sol := (amplitude_orbit (target p) hl s.m s.q a.2.2 a.1 a.2.1 z s.horizon).mpr hz
  refine ⟨⟨z,sol⟩,?_⟩
  intro I hi sub S
  have inside : S ⊆ Ico 0 w := by
    rintro _ ⟨t,ht,y,hy,rfl⟩
    have orb := (amplitude_orbit (target p) hl s.m s.q a.2.2 a.1 a.2.1 y t).mp hy
    obtain ⟨_,_,u,hu,lt⟩ := h.all hh (sub ht) orb
    exact ⟨Metric.infDist_nonneg,(Metric.infDist_le_dist_of_mem
      (show circle u ∈ mirrorAxis from ⟨u,Ioo_subset_Icc_self hu,rfl⟩)).trans_lt lt⟩
  obtain ⟨t,ht⟩ := hi
  have part : GCBirthOrbitOn (L • target p) s.m s.q (rescaleBirth L a) z t :=
    ⟨sol.1,fun u hu => sol.2 u (Icc_subset_Icc_right (sub ht).2 hu)⟩
  refine ⟨⟨_,t,ht,z,part,rfl⟩,inside,isCompact_Icc.isBounded.subset (inside.trans Ico_subset_Icc_self),
    Metric.diam_le_of_forall_dist_le hw.le ?_⟩
  intro x hx y hy
  obtain ⟨xl,xu⟩ := inside hx
  obtain ⟨yl,yu⟩ := inside hy
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith

def WidthLaw (p : Poly) (θ m w R d M : ℝ) : Prop :=
  ∀ R' d' : ℝ, 0 < R' → R' ≤ R → 0 < d' → d' ≤ d →
    ∀ e₀ e₁ : ℝ, 0 < e₀ → e₀ < e₁ → e₁ ≤ M →
      ∀ q T t r : ℝ, q ≠ 0 → 0 < t →
        ∀ᶠ L : ℝ in atTop, WidthBound (windowSpec p θ L m q T r t R' d' e₀ e₁) (L • target p) w

theorem width_law (hh : IsHarmonic p) (hp : Seed.Fits p) (h : D.TimeHorizon)
    {m r M : ℝ} (hm : 0 < m) (hr : 0 < r) (_hM : 0 < M) :
    ∃ R d : ℝ, 0 < R ∧ 0 < d ∧ d < centralPitch θ ∧ WidthLaw p θ m r R d M := by
  let K := √(2*centralPitch θ*M/m) + 1
  have kp : 0 < K := by unfold K; positivity
  obtain ⟨U,hu,control⟩ := D.uniform_duration hh hp h hm hr kp
  obtain ⟨R,d,rp,dp,cap,_,geom⟩ := D.window_near hh hp hu
  refine ⟨R,d,rp,dp,cap,?_⟩
  intro R' d' _ rad dp' wid e₀ e₁ ep _ le q T t a hq ht
  obtain ⟨eq,prop⟩ := geom R' d' m e₀ e₁ rad dp' wid hm ep
  have ev : ∀ᶠ L : ℝ in atTop, ∀ b ∈ referenceSet p θ R' m e₀ e₁ d',
      TubeOrbit p m (L*q) r t b := by
    filter_upwards [control q hq t ht] with L hl b hb
    rw [eq] at hb
    obtain ⟨label,mp,bd⟩ := prop b hb
    refine hl b mp ?_ label
    have a : b.2.2 ≤ 2*centralPitch θ*M :=
      bd.trans (mul_le_mul_of_nonneg_left le (mul_nonneg (by norm_num) (centralPitch_pos θ).le))
    exact (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right a hm.le)).trans_lt (lt_add_one _)
  filter_upwards [ev,eventually_gt_atTop (0:ℝ)] with L good hl
  rw [windowSpec_eq hl]
  apply width_of_tube hl hh hr
  simp only [BandSpec.reference,bandSpec,trappedReference_rescale hl]
  rintro _ ⟨b,hb,rfl⟩
  exact ⟨b,rfl,good b hb⟩

end PlasmaLean.Circular.Construction.Flow.PhaseData

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularReferenceBounce

/-! # Uniform reference periods on the same thermal window -/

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

theorem ReferenceBounce.mono {B : Euclid3 → Euclid3} {b : GCBirth} {m P P' r : ℝ}
    (h : ReferenceBounce B m P r b) (le : P ≤ P') : ReferenceBounce B m P' r b := by
  obtain ⟨X,w,l,k,t,lt,ht,at0,line,T,τ,q,v,tp,up,bd,rest⟩ := h
  exact ⟨X,w,l,k,t,lt,ht,at0,line,T,τ,q,v,tp,up,bd.trans le,rest⟩

/-- Upper period bound for every trapped birth of a given specification. -/
def BounceCap (s : BandSpec) (B : Euclid3 → Euclid3) (P r : ℝ) : Prop :=
  ∀ b ∈ s.reference B, ReferenceBounce B s.m P r b

include D in
/-- The lower energy cutoff and positive pitch floor keep the speed
scale away from zero, uniformly in magnetic amplitude. -/
theorem period_window (hh : IsHarmonic p) (hp : Seed.Fits p)
    {m r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    ∃ R d : ℝ, 0 < R ∧ 0 < d ∧ d < centralPitch θ ∧
      ∀ R' d' : ℝ, R' ≤ R → 0 < d' → d' ≤ d → ∀ e₀ e₁ : ℝ, 0 < e₀ →
        ∃ P : ℝ, 0 < P ∧ ∀ L q T t a : ℝ, 0 < L →
          BounceCap (windowSpec p θ L m q T a t R' d' e₀ e₁) (L • target p) P r := by
  obtain ⟨M,mp,near⟩ := D.bounce_scale hh hp hr
  obtain ⟨R,d,rp,dp,cap,_,geom⟩ := D.window_near hh hp near
  refine ⟨R,d,rp,dp,cap,?_⟩
  intro R' d' rad dl du e₀ e₁ ep
  have i := sub_pos.mpr (du.trans_lt cap)
  let c := √((centralPitch θ-d')*e₀/m)
  have cp : 0 < c := Real.sqrt_pos.mpr (div_pos (mul_pos i ep) hm)
  refine ⟨M/c,div_pos mp cp,?_⟩
  intro L q T t a hl
  rw [windowSpec_eq hl]
  unfold BounceCap BandSpec.reference
  simp only [bandSpec,trappedReference_rescale hl]
  rintro _ ⟨b,hb,rfl⟩
  obtain ⟨eq,prop⟩ := geom R' d' m e₀ e₁ rad dl du hm ep
  have mem : b ∈ referenceSet p θ R' m e₀ e₁ d' := hb
  rw [eq] at mem
  obtain ⟨label,mu,_⟩ := prop b mem
  have lb : (centralPitch θ-d')*e₀ ≤ b.2.2 :=
    (mul_le_mul_of_nonneg_left mem.2.1.1 i.le).trans
      ((le_div_iff₀ (ep.trans_le mem.2.1.1)).mp mem.2.2.1)
  have lim : c ≤ speedScale m b :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right lb hm.le)
  exact (label m L b hm hl mu rfl).mono (div_le_div_of_nonneg_left mp.le cp lim)

end PlasmaLean.Circular.Construction.Flow.PhaseData

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTangent
public import PlasmaLean.Design.CircularColumnRegular
public import PlasmaLean.Design.CircularMovingData
public import PlasmaLean.Design.CircularMovingSigns

/-! # Normalized periodic corrections at every admissible magnetic circle -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation

variable {τ s r δ ε c : ℝ} {E : Plane → Plane} {k : ℕ} {Y : ℝ → Plane}


def Correctable (τ s r c : ℝ) (E : Plane → Plane) (Y : ℝ → Plane) : Prop :=
  ∃ (ξ h : ℝ → ℝ) (b : ℝ), ξ 0 = 0 ∧ Continuous ξ ∧ Continuous h ∧
    Function.Periodic ξ (2*π) ∧ Function.Periodic h (2*π) ∧
    FrameStep τ s (shift τ s r) c E (embed r Y) (deriv (embed r Y)) ξ h b

theorem Stage.correctable (st : Stage τ s r δ E k Y c) (hd : δ ≤ 1/2)
    (hd' : 2*δ*(|τ|+1) ≤ 1/8) (hf : GoodFrequency τ s r) (ht : τ ≠ 0)
    (hs : s ≠ 0) (size : |s| ≤ 1) (sm : SmallError 300 ε 1 5 E) (he : ε ≤ 1/8)
    (te : ε < |τ|) : Correctable τ s r c E Y := by
  obtain ⟨dx,cw,pw⟩ := st.tangent
  obtain ⟨ck,pk,bnd⟩ := st.column_regular hd hf.1 sm
  obtain ⟨ha,bound,sign⟩ := st.moving_signs hd hd' he te size dx bnd
  obtain ⟨hl,hn,dd,hk⟩ := st.moving_data hd hf.1 sm hs dx cw pw ck pk ha
  have hw (t : ℝ) : (deriv (embed r Y) (t+shift τ s r)).1 ≠ 0 := by
    linarith [st.tangent_lower hd dx (t+shift τ s r)]
  obtain ⟨ξ,h,b,cx,ch,px,ph,a⟩ := correct_frame hf ht hs size hw ha bound hl hn dd hk sign
  exact ⟨fun t => ξ t - ξ 0,h,b,sub_self _,cx.sub (continuous_const (y := ξ 0)),ch,
    fun t => congrArg (fun x => x-ξ 0) (px t),ph,a.normalize⟩

end CircleEquation
open CircleEquation

theorem MagneticTwist.moving_corrections {p : Poly} {A B τ : ℝ}
    {g : Flow p (2*π)} (h : g.MagneticTwist A B τ)
    (hh : IsHarmonic p) (hp : Seed.Fits p) (hA : 0 < A) (hB : 0 < B)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B) (hd : A^2-B^2=4*(5/2)/omega)
    (ht : τ ≠ 0) :
    ∃ (e : OpenPartialHomeomorph Plane Plane) (E : ℝ → Plane → Plane) (δ : ℝ),
      (0:Plane) ∈ e.source ∧ e 0 = 0 ∧ 0 < δ ∧ δ ≤ 1/2 ∧
      ∀ K : ℕ, ∃ k ≥ K, ∀ᶠ s : ℝ in 𝓝[≠] 0,
        g.Represents e A B s 1 5 (twistStep τ s (E s)) ∧
        MeetsGraphs 1 5 (twistStep τ s (E s)) ∧
        ∃ r, GoodFrequency τ s r ∧ Stage τ s r δ (E s) k 0 0 ∧
          ∀ l : ℕ, ∀ Y c, Stage τ s r δ (E s) l Y c → Correctable τ s r c (E s) Y := by
  obtain ⟨e,E,src,h0,small⟩ := h.small_twist hh hp hA hB ha hb hd zero_lt_one 5
  let δ := 1/(16*(|τ|+1))
  have dp : 0 < δ := by unfold δ; positivity
  have dl : δ ≤ 1/2 := by
    unfold δ
    rw [div_le_iff₀ (by positivity)]
    linarith [abs_nonneg τ]
  have dt : 2*δ*(|τ|+1) ≤ 1/8 := by
    unfold δ
    apply le_of_eq
    field_simp
    norm_num
  refine ⟨e,E,δ,src,h0,dp,dl,?_⟩
  intro K
  obtain ⟨k,large⟩ := exists_nat_gt (max (K:ℝ) (1/δ))
  obtain ⟨big,inv⟩ := max_lt_iff.mp large
  have kp : (0:ℝ) < k := lt_of_le_of_lt (by positivity) big
  have kd : 1/(k:ℝ) ≤ δ := (div_le_iff₀ kp).mpr (by
    rw [mul_comm]; exact (div_le_iff₀ dp).mp inv.le)
  let a := min (1/(k:ℝ)^64) (min (1/8) (|τ|/2))
  have pa : 0 < a := by unfold a; positivity
  have size : ∀ᶠ s : ℝ in 𝓝 0, |s| < 1 :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds (by simp))
  refine ⟨k,by exact_mod_cast big.le,?_⟩
  filter_upwards [small 300 a pa,good_frequency ht,size.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with s sm freq sz hs
  obtain ⟨r,hf⟩ := freq
  refine ⟨sm.2.1,sm.2.2,r,hf,Stage.initial kd hf.1 sm.1 (min_le_left _ _),?_⟩
  intro l Y c st
  exact st.correctable dl dt hf ht hs sz.le sm.1
    ((min_le_right _ _).trans (min_le_left _ _))
    (((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self (abs_pos.mpr ht)))

end PlasmaLean.Circular.Construction.Flow

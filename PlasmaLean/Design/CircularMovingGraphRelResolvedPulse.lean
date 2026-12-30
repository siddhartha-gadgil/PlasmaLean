/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedCone

/-! # Comparison in a shrinking cone with a nonzero initial curl -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Exterior
open Pulse.Exterior
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {D H : Flight.Field}
    {x₀ : Total} {f : ℝ → Total}
    {φ χ : Weight}

variable {Y : Pulse.Exterior.Profile} {t : ℝ}

variable {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {u₀ : MaxwellGroup.State}
  {u : History T} {L K C α : ℝ} {ψ : ℝ × Space → ℝ}
variable {V : ℝ → Cell} {ε τ J B : ℝ} {F : Space → Space}

namespace Departure
variable {d : ℝ}

theorem pulse_bound (r : Pulse a h m pm k p D δ R x₀ u₀ u f)
    (pd : 0 < δ) (cy : ∀ i, ContDiff ℝ 1 (Y i)) (sy : ∀ i, HasCompactSupport (Y i))
    (rad : Radial Y) (cost : Cost G ρ q Y L K C) (hk : 0 ≤ K) (hc : 0 ≤ C)
    (v : ∀ t ∈ Icc 0 T, ⇑(V t) =ᵐ[Species.μ] value Y t)
    (ode : ∀ t ∈ Ioo 0 T, ∀ᵐ y ∂Species.μ, dt Y t y = G t (V t) y - ρ * V t y)
    (off : ∀ t ∈ Icc 0 T, ∀ᵐ z ∂ν, L < ‖z.2.2‖ → f t z = 0)
    (mv : ∀ t ∈ Icc 0 T, MemLp (⇑(V t)) 2 Species.μ)
    (ov : ∀ t ∈ Icc 0 T, confined L (V t))
    (mag : ∀ᵐ x, u₀ x = magnetic (F x)) (c : Space)
    (station : Departure u₀ c (J+τ) d) (unit : k.UnitAt τ)
    (ph : 0 ≤ τ) (le : τ ≤ ε) (pr : T+ε ≤ J)
    (budget : ∀ t ∈ Icc 0 T, M+t*N ≤ B)
    (smooth : ContDiff ℝ 1 ψ) (s : HasCompactSupport ψ)
    (pn : ∀ x, 0 ≤ ψ x) (pu : ∀ t ∈ Icc 0 T, ∀ x, ψ (t,x) ≤ 1)
    (inr : ∀ t ∈ Icc 0 T, ∀ x ∈ ball c (J-ε-t), ψ (t,x) = 1)
    (ext : ∀ t ∈ Icc 0 T, ∀ x ∉ ball c (J-t), ψ (t,x) = 0)
    (bound : ∀ t ∈ Ioo 0 T, ∀ x v, ‖v‖ ≤ 1 →
      fderiv ℝ ψ (t,x) (1,v) ≤ -(0:ℝ) * ψ (t,x)) :
    ContinuousOn (squareMass ψ f V) (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, Integrable (fun x => distSq (atPoint (f t) x) (V t) * ψ (t,x))) ∧
    ∀ t ∈ Icc 0 T, squareMass ψ f V t ≤
      (squareMass ψ f V 0 + C*T^3*(2*(rim J ε * (CapLocal.ceiling q B L)^2)+2*d)) *
        Real.exp ((1+K+C*T^2*(2*flowCost q L))*T) := by
  obtain ⟨cx,ix,_⟩ := balance r pd cy sy rad cost v ode smooth s pn bound off mv ov
  have z (t) (ht : t ∈ Icc 0 T) := radial_zero pm q rad (v t ht)
  have o (t) (ht : t ∈ Icc 0 T) : ∀ᵐ y ∂ν, y.2.2 ∉ closedBall 0 L → f t y = 0 :=
    (off t ht).mono fun _ j l => j (not_le.mp (mt mem_closedBall_zero_iff.mpr l))
  have field {s : ℝ} (hs : s ∈ Icc 0 T) := maxwell r.evolution mag c station unit ph le pr budget o mv ov z pn pu inr ext cx ix hs
  have rhs : 0 ≤ 2*(rim J ε * (CapLocal.ceiling q B L)^2)+2*d := by
    have hd := station.nonneg
    have := ph.trans le
    unfold rim
    positivity
  refine ⟨cx,ix,fun t ht => scalar hk hc (mul_nonneg (by norm_num) (flow_pos q L)) rhs cx
    (electric_integrals_sq (E k p u) smooth.continuous s).2 (square_nonneg pn f V)
    ?_ (fun _ j => field j) ht⟩
  intro b hb
  have j : Icc (0:ℝ) b ⊆ Icc 0 T := Icc_subset_Icc_right hb.2
  have g : Ioo (0:ℝ) b ⊆ Ioo 0 T := Ioo_subset_Ioo_right hb.2
  have m := (balance (r.prefix hb.1 hb.2) pd cy sy rad cost (fun _ h => v _ (j h))
    (fun _ h => ode _ (g h)) smooth s pn (fun _ h => bound _ (g h))
    (fun _ h => off _ (j h)) (fun _ h => mv _ (j h)) (fun _ h => ov _ (j h))).2.2
  simp only [neg_zero] at ⊢
  refine m.trans_eq (congrArg (_ + ·) (congrArg (C * ·) (intervalIntegral.integral_congr ?_)))
  intro t ht
  rw [uIcc_of_le hb.1] at ht
  simp_rw [← observedE_apply,prefix_observed (p:=p) hb.2 u ht]
theorem shrinking_cone (r : Pulse a h m pm k p D δ R x₀ u₀ u f)
    (pd : 0 < δ) (cy : ∀ i, ContDiff ℝ 1 (Y i)) (sy : ∀ i, HasCompactSupport (Y i))
    (rad : Radial Y) (cost : Cost G ρ q Y L K C) (hk : 0 ≤ K) (hc : 0 ≤ C)
    (v : ∀ t ∈ Icc 0 T, ⇑(V t) =ᵐ[Species.μ] value Y t)
    (ode : ∀ t ∈ Ioo 0 T, ∀ᵐ y ∂Species.μ, dt Y t y = G t (V t) y - ρ * V t y)
    (off : ∀ t ∈ Icc 0 T, ∀ᵐ z ∂ν, L < ‖z.2.2‖ → f t z = 0)
    (mv : ∀ t ∈ Icc 0 T, MemLp (⇑(V t)) 2 Species.μ)
    (ov : ∀ t ∈ Icc 0 T, confined L (V t))
    (mag : ∀ᵐ x, u₀ x = magnetic (F x)) (c : Space)
    (station : Departure u₀ c (J+τ) d) (unit : k.UnitAt τ)
    (ph : 0 ≤ τ) (le : τ ≤ ε) (pr : T+ε ≤ J)
    (budget : ∀ t ∈ Icc 0 T, M+t*N ≤ B)
    (ep : 0 < ε)
    (initial : IntegrableOn (fun x => distSq (atPoint (f 0) x) (V 0)) (ball c J)) :
    ∀ t ∈ Icc 0 T, IntegrableOn (fun x => distSq (atPoint (f t) x) (V t)) (ball c (J-ε-t)) ∧
    (∫ x in ball c (J-ε-t), distSq (atPoint (f t) x) (V t)) ≤
      ((∫ x in ball c J, distSq (atPoint (f 0) x) (V 0)) +
        C*T^3*(2*(rim J ε * (CapLocal.ceiling q B L)^2)+2*d)) *
        Real.exp ((1+K+C*T^2*(2*flowCost q L))*T) := by
  obtain ⟨ψ,smooth,s,pn,pu,inr,ext,bound⟩ := ramp c J T ep
  obtain ⟨_,i,j⟩ := pulse_bound r pd cy sy rad cost hk hc v ode off mv ov mag c
    station unit ph le pr budget smooth s pn pu inr ext bound
  have h₀ : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,p⟩
  have z : squareMass ψ f V 0 ≤ ∫ x in ball c J, distSq (atPoint (f 0) x) (V 0) := by
    unfold squareMass
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=ball c J)
      (fun x hx => by rw [ext 0 h₀ x (by simpa using hx),mul_zero])]
    exact integral_mono ((i 0 h₀).integrableOn) initial fun x =>
      mul_le_of_le_one_right (dist_pos ..) (pu 0 h₀ x)
  intro t ht
  have eq : ∀ᵐ x ∂volume.restrict (ball c (J-ε-t)),
      distSq (atPoint (f t) x) (V t) * ψ (t,x) = distSq (atPoint (f t) x) (V t) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x h
    rw [inr t ht x h,mul_one]
  refine ⟨(i t ht).integrableOn.congr eq,?_⟩
  rw [← integral_congr_ae eq]
  exact (setIntegral_le_integral (i t ht) (ae_of_all _ fun x =>
    mul_nonneg (dist_pos ..) (pn _))).trans ((j t ht).trans
      (mul_le_mul_of_nonneg_right (add_le_add z le_rfl) (Real.exp_pos _).le))

theorem phase_cone (r : Pulse a h m pm k p D δ R x₀ u₀ u f)
    (pd : 0 < δ) (cy : ∀ i, ContDiff ℝ 1 (Y i)) (sy : ∀ i, HasCompactSupport (Y i))
    (rad : Radial Y) (cost : Cost G ρ q Y L K C) (hk : 0 ≤ K) (hc : 0 ≤ C)
    (v : ∀ t ∈ Icc 0 T, ⇑(V t) =ᵐ[Species.μ] value Y t)
    (ode : ∀ t ∈ Ioo 0 T, ∀ᵐ y ∂Species.μ, dt Y t y = G t (V t) y - ρ * V t y)
    (off : ∀ t ∈ Icc 0 T, ∀ᵐ z ∂ν, L < ‖z.2.2‖ → f t z = 0)
    (mv : ∀ t ∈ Icc 0 T, MemLp (⇑(V t)) 2 Species.μ)
    (ov : ∀ t ∈ Icc 0 T, confined L (V t))
    (mag : ∀ᵐ x, u₀ x = magnetic (F x)) (c : Space)
    (station : Departure u₀ c (J+τ) d) (unit : k.UnitAt τ)
    (ph : 0 ≤ τ) (le : τ ≤ ε) (pr : T+ε ≤ J)
    (budget : ∀ t ∈ Icc 0 T, M+t*N ≤ B)
    (ep : 0 < ε) :
    ∀ t ∈ Icc 0 T,
    (∫ z in ball c (J-ε-t) ×ˢ univ, ‖f t z - value Y t z.2‖^2 ∂ν) ≤
      ((∫ z in ball c J ×ˢ univ, ‖f 0 z - value Y 0 z.2‖^2 ∂ν) +
        C*T^3*(2*(rim J ε * (CapLocal.ceiling q B L)^2)+2*d)) *
        Real.exp ((1+K+C*T^2*(2*flowCost q L))*T) := by
  intro t ht
  have z : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,p⟩
  have j := phase_eq c J 0 (Sample.initial_square (r.evolution.box 0 z)) (mv 0 z) (v 0 z)
  rw [← j.2,← (phase_eq c (J-ε-t) t (Sample.initial_square (r.evolution.box t ht))
    (mv t ht) (v t ht)).2]
  exact (shrinking_cone r pd cy sy rad cost hk hc v ode off mv ov mag c station unit
    ph le pr budget ep j.1 t ht).2


end Departure

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Exterior

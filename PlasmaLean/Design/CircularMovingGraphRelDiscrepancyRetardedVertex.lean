/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import TauCeti.Analysis.Distribution.AELeOfIntegral
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedDual

/-! # Testing both signs on the vertex ball -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

variable {t R : ℝ} {D : Set Space} {Y : Spacetime → ℝ} {a : Space}
    {u v : Space → ℝ}

theorem positive (i : IntegrableOn v (ball a R))
    (h : ∀ K : Space → ℝ, ContDiff ℝ ∞ K → HasCompactSupport K →
      tsupport K ⊆ ball a R → (∀ x, 0 ≤ K x) → 0 ≤ ∫ x in ball a R, K x * v x) :
    ∀ᵐ x ∂volume.restrict (ball a R), 0 ≤ v x := by
  rw [ae_restrict_iff_subtype measurableSet_ball]
  apply TauCeti.ae_nonneg_of_forall_integral_mul_nonneg
    (Ω:=⟨ball a R,isOpen_ball⟩)
    ((integrableOn_iff_comap_subtypeVal measurableSet_ball).mp i).locallyIntegrable
  intro ψ p
  exact (integral_subtype_comap measurableSet_ball (fun x => ψ x * v x)).symm ▸
    h ψ ψ.contDiff ψ.hasCompactSupport ψ.tsupport_subset p

theorem local_le (i : IntegrableOn u (ball a R)) (j : IntegrableOn v (ball a R))
    (h : ∀ K : Space → ℝ, ContDiff ℝ ∞ K → HasCompactSupport K →
      tsupport K ⊆ ball a R → (∀ x, 0 ≤ K x) →
      (∫ x, K x * u x) ≤ ∫ x, K x * v x) :
    ∀ᵐ x ∂volume.restrict (ball a R), u x ≤ v x := by
  suffices ∀ᵐ x ∂volume.restrict (ball a R), 0 ≤ (v-u) x from
    this.mono fun _ l => sub_nonneg.mp l
  apply positive (j.sub i)
  intro K ck hk sk pk
  obtain ⟨B,b⟩ := hk.exists_bound_of_continuous ck.continuous
  have m := ck.continuous.aestronglyMeasurable (μ:=volume.restrict (ball a R))
  have eq (f : Space → ℝ) : (∫ x in ball a R, K x * f x) = ∫ x, K x * f x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport fun e => hx (sk e)) _
  simp only [Pi.sub_apply,mul_sub]
  erw [integral_sub (j.bdd_mul m (ae_of_all _ b)) (i.bdd_mul m (ae_of_all _ b))]
  exact sub_nonneg.mpr (by rw [eq u,eq v]; exact h K ck hk sk pk)

theorem local_abs (i : IntegrableOn u (ball a R)) (j : IntegrableOn v (ball a R))
    (h : ∀ K : Space → ℝ, ContDiff ℝ ∞ K → HasCompactSupport K →
      tsupport K ⊆ ball a R → (∀ x, 0 ≤ K x) →
      |∫ x, K x * u x| ≤ ∫ x, K x * v x) :
    ∀ᵐ x ∂volume.restrict (ball a R), |u x| ≤ v x := by
  have e := local_le i j fun K c k s p => (le_abs_self _).trans (h K c k s p)
  have g : ∀ᵐ x ∂volume.restrict (ball a R), -u x ≤ v x := by
    apply local_le (u:= -u) i.neg j
    intro K c k s p
    simp only [Pi.neg_apply,mul_neg,integral_neg]
    exact (neg_le_abs _).trans (h K c k s p)
  filter_upwards [e,g] with x l r
  exact abs_le.mpr ⟨neg_le.mp r,l⟩

variable {m α : Fin 6 → ℝ} {b : Symbol} {L : ℝ} {c : Retarded.Profile}
    {rate : Fin 6 → ℝ → ℝ}

theorem vertex (pm : ∀ i, 0 < m i) (e : Smooth b) (cc : ∀ i, Continuous (c i))
    (sg : Sample.Singular L rate) (off : ∀ i, α i ≤ 0 → ∀ r > 0, rate i r = 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {t : ℝ} {D : Set Space} {a : Space} {R : ℝ}
      {F Q : Slots ℝ} {G : Slots Space} {Y : Spacetime → ℝ} {u : Space → ℝ},
      IsCompact D → closedBall a (R+t) ⊆ D → IntegrableOn u (ball a R) →
      Envelope Y → Budget t L D α F Q G Y → Probe t L a R D F c b u →
      (∀ K : Space → ℝ, ContDiff ℝ ∞ K → HasCompactSupport K →
        tsupport K ⊆ ball a R → (∀ x, 0 ≤ K x) → Balance t L D m rate F Q G b K) →
      ∀ᵐ x ∂volume.restrict (ball a R), |u x| ≤ A * wave t Y x := by
  obtain ⟨B,pb,bd⟩ := flux_bound pm e cc sg off
  refine ⟨|1 / (4 * π)| * B,by positivity,?_⟩
  intro t D a R F Q G Y u cp sub iu en bg probe law
  apply local_abs iu ((en.wave_int t a R).const_mul _)
  intro K ck hk sk pk
  rw [probe K ck hk sk pk, abs_mul]
  have d := bd cp (ck.of_le (by simp)) pk bg (law K ck hk sk pk)
  refine (mul_le_mul_of_nonneg_left d (abs_nonneg _)).trans_eq ?_
  rw [dual en ck.continuous hk cp sk sub,← mul_assoc,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays

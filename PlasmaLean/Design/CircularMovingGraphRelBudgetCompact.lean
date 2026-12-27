/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBudgetProbe

/-! # Kinetic balances on the actual smoothed pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species Average
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
namespace Pulse

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    (r : Pulse a h m pm k p D δ R x₀ u₀ u f)

include r

omit r in
theorem gain (a : Source q T ρ M N P G) (h : ∀ i, Measurable (rate i)) (δ : ℝ) : Gain (a.gain h δ)
    (a.K + ‖δ⁻¹ • (RelJump.multi h δ).mix 1‖₊) T := by
  let L := δ⁻¹ • (RelJump.multi h δ).mix 1
  have d := RelFiber.lift_gain ENNReal.one_ne_top a.joint a.lip a.zero T
  exact ⟨d.joint.add (L.continuous.comp continuous_snd),
    fun t ht => (d.lip t ht).add L.lipschitzWith⟩

theorem net_cont : Continuous (fun t => a.net h δ t (f t)) :=
  ((gain a h δ).along r.evolution.equation.cont).sub (r.evolution.equation.cont.const_smul (ρ+δ⁻¹))

theorem initial : f 0 = x₀ :=
  r.evolution.equation.initial (streaming m q pm (E k p u) (B k p D u)) p

theorem compact_identity {φ : Weight} (c : ∀ i, ContDiff ℝ 1 (φ i))
    (s : ∀ i, HasCompactSupport (φ i)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    moment φ t (f t) = moment φ 0 x₀ + ∫ v in (0:ℝ)..t,
      moment φ v (a.net h δ v (f v)) +
        moment (stream m q (E k p u) (B k p D u) φ) v (f v) := by
  have w : Test φ := ⟨fun i => (c i).continuous,s⟩
  have j := stream_test m q (E k p u) (B k p D u) c s pm
  have id := weak_identity m q pm (E k p u) (B k p D u) (gain a h δ) r.evolution.equation ht
    w.reg j.reg (test_derivative m q pm (E k p u) (B k p D u) c s)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,← intervalIntegral.integral_ofReal,← w.probe_eq,← w.probe_eq,id]
  congr 1
  apply intervalIntegral.integral_congr
  intro v _
  dsimp only
  rw [Complex.ofReal_add,← w.probe_eq,← j.probe_eq,Source.net,map_sub,map_smul]
  abel

theorem support : ∃ C : Set (ℝ × Point), IsCompact C ∧ ∀ t ∈ Icc 0 T, ∀ᵐ z ∂ν,
    (t,z.1,z.2.2) ∉ C → f t z = 0 ∧ a.net h δ t (f t) z = 0 := by
  let g := fun s => ‖q‖ * ‖observedE k p u s‖
  have cg : Continuous g := continuous_const.mul (observedE_cont k p u).norm
  obtain ⟨L,b⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((radius_cont P cg).continuousOn (s := Icc 0 T))
  let C := Icc 0 T ×ˢ (closedBall (0 : Space) (R+T) ×ˢ closedBall (0 : Space) (max P L))
  refine ⟨C,isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)),?_⟩
  intro t ht
  have x := (r.location t ht).1
  have y : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 (max P L) → f t z = 0 := by
    have le := (le_abs_self _).trans ((b t ht).trans (le_max_right P L))
    exact ((r.location t ht).2).mono fun z e h => e (mt (@closedBall_subset_closedBall Space _
      0 _ _ le _) h)
  filter_upwards [x,y,a.local_gain h δ t ht 0 (R+t) (f t) x,
    a.momentum h δ t ht _ (le_max_left P L) (f t) y,
    Lp.coeFn_sub (a.gain h δ t (f t)) ((ρ+δ⁻¹) • f t),Lp.coeFn_smul (ρ+δ⁻¹) (f t)]
    with z i j v w l s off
  have pair : f t z = 0 ∧ a.gain h δ t (f t) z = 0 := by
    by_cases hx : z.1 ∈ closedBall 0 (R+t)
    · have hy : z.2.2 ∉ closedBall 0 (max P L) :=
        fun hy => off ⟨ht,closedBall_subset_closedBall (add_le_add_right ht.2 R) hx,hy⟩
      exact ⟨j hy,w hy⟩
    exact ⟨i hx,v hx⟩
  exact ⟨pair.1,by rw [Source.net,l,Pi.sub_apply,s,Pi.smul_apply,pair.1,pair.2,smul_zero,sub_zero]⟩

end Pulse
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild

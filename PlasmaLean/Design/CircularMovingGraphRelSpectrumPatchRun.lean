/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumPatchPulse

/-! # Velocity moments on translated patches -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open Average (Spacetime BoundedBox Channel)

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℕ → ℝ}
    {G : ℕ → ℝ → Cell → Cell} {a : ∀ n, Source q (T n) (ρ n) (M n) (N n) (P n) (G n)}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : ℕ → MaxwellGroup.Kernel} {p : ∀ n, 0 ≤ T n} {D : ℕ → Flight.Field}
    {x₀ : ℕ → Total} {u₀ : ℕ → MaxwellGroup.State}
    {u : ∀ n, History (T n)} {f : ℕ → ℝ → Total}

/-- A single measurable choice of representatives suffices for every translated patch. -/
theorem run_representatives
    (r : ∀ n, Pulse (a n) h m pm (k n) (p n) (D n) (δ n) (R n) (x₀ n) (u₀ n) (u n) (f n))
    {L : ℝ}
    (off : ∀ n t, t ∈ Icc 0 (T n) → ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → f n t z = 0) :
    ∃ F : Fin 6 → ℕ → Spacetime → Space → ℝ, ∀ i n,
      Measurable (Function.uncurry (F i n)) ∧ Integrable (Function.uncurry (F i n)) volume ∧
      Represents (T n) i (f n) (Function.uncurry (F i n)) ∧
      ∀ x v, v ∉ closedBall 0 L → F i n x v = 0 := by
  choose A ma ai ra using fun (i : Fin 6) (n : ℕ) =>
    path_representative (r n).evolution.equation.cont (T n) i
  have ms : MeasurableSet ((univ : Set Spacetime) ×ˢ closedBall (0:Space) L) :=
    MeasurableSet.univ.prod measurableSet_closedBall
  exact ⟨fun i n x v => trim L (A i n) (x,v), fun i n =>
    ⟨(ma i n).indicator ms,(ai i n).indicator ms,(ra i n).trimmed (off n),
      by intro x v hv; simp [trim,hv]⟩⟩

theorem run_extract
    (r : ∀ n, Pulse (a n) h m pm (k n) (p n) (D n) (δ n) (R n) (x₀ n) (u₀ n) (u n) (f n))
    (ct : ∀ i, ContinuousOn (rate i) (Ioi 0)) (pr : ∀ i, ∀ v > 0, 0 ≤ rate i v)
    (pd : ∀ n, 0 < δ n) {C : ℝ} (cf : ∀ n, M n+T n*N n ≤ C)
    (ca : ∀ n, ρ n*(M n+T n*N n)+N n ≤ C)
    {L : ℝ} (pl : 0 < L) {S : ℝ} (ps : 0 ≤ S) (le : ∀ n, S ≤ T n)
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ}
    (rep : ∀ i n, Measurable (Function.uncurry (F i n)) ∧ Integrable (Function.uncurry (F i n)) volume ∧
      Represents (T n) i (f n) (Function.uncurry (F i n)) ∧
      ∀ x v, v ∉ closedBall 0 L → F i n x v = 0)
    (y : ℕ → Space)
    (loc : ∀ r : ℝ, 0 ≤ r → ∃ J : ℝ, ∀ n t,
      (∫ x in ball (y n) r, ‖(E (k n) (p n) (u n)).val t x‖^2) +
      (∫ x in ball (y n) r, ‖(B (k n) (p n) (D n) (u n)).val t x‖^2) ≤ J)
    {K : Set Spacetime} (ck : IsCompact K) (sub : K ⊆ slab S) :
    ∃ z : ℕ → ℕ, StrictMono z ∧ ∃ g : Fin 6 → Spacetime → Space → ℝ, ∀ i,
      LimitBox C (g i) ∧ Convergent K L (fun n x => F i (z n) (move (y (z n)) x)) (g i) := by
  obtain ⟨χ,r',c,kc,ss,one,pr',sc⟩ := patch ck sub
  obtain ⟨J,b⟩ := loc r' pr'
  obtain ⟨W,d⟩ := kc.exists_bound_of_continuous c.continuous
  have pc := (add_nonneg (a 0).safe.start.le (mul_nonneg (p 0) (a 0).safe.growth)).trans (cf 0)
  have bd (n) := intensity_ball ps (shift_compact (y n) kc) (shift_sub (y n) ss)
      (shift_loc (y n) sc) (E (k n) (p n) (u n)) (B (k n) (p n) (D n) (u n))
      (U:=J) (V:=J)
      (fun t _ => le_trans (le_add_of_nonneg_right (integral_nonneg (fun _ => sq_nonneg _))) (b n t))
      (fun t _ => le_trans (le_add_of_nonneg_left (integral_nonneg (fun _ => sq_nonneg _))) (b n t))
  exact PatchData.six (F:=fun i n x => F i n (move (y n) x))
      (J:=fun i => (W*C*‖q i‖)^2*(S*(2*J+2*J))*(Average.ν (L+1)).real univ)
      (fun i n => patch_data (r n) i (cf n) (ca n) c kc (le n) ss d ck one (y n) (bd n)
        (rep i n).1 (rep i n).2.1 (rep i n).2.2.1 (rep i n).2.2.2)
      pm ct pr pd pc pl c kc ss ck one

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

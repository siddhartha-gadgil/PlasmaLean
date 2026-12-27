/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpecies
public import PlasmaLean.Design.CircularMovingGraphWaveZoneTransport

/-! # Volume-preserving relativistic transport with a species coordinate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Flight.Species
open Fields Set MeasureTheory Filter Topology
open scoped ENNReal

def combine (w : Fin 6 → C(Point,Point)) (z : Phase) : Phase :=
  let y := w z.2.1 (z.1,z.2.2)
  (y.1,z.2.1,y.2)

theorem combine_cont : Continuous (Function.uncurry combine) := by
  let X := (Fin 6 → C(Point,Point)) × Phase
  have c : Continuous (fun x : X => x.1 x.2.2.1 (x.2.1,x.2.2.2)) := by
    apply Continuous.eval
    · rw [continuous_iff_continuousAt]
      intro x
      have h : Continuous (fun y : X => y.2.2.1) := by unfold X; fun_prop
      exact ((continuous_apply x.2.2.1).comp continuous_fst).continuousAt.congr
        ((h.continuousAt.eventually (isOpen_discrete {_} |>.mem_nhds rfl)).mono
          fun y e => by simp only [Function.comp_apply,show y.2.2.1 = x.2.2.1 from e])
    · unfold X; fun_prop
  exact c.fst.prodMk ((by unfold X; fun_prop : Continuous (fun x : X => x.2.2.1)).prodMk c.snd)

variable (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (E B : Field)
  (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type} {l : Filter ι} {D H : ι → Field}
  {δ : ι → ℝ} {s t : ℝ}

theorem limit (hp : p ≠ ⊤) (lim : Tendsto δ l (𝓝 0))
    (close : ∀ᶠ n in l, ∀ u ∈ uIcc s t, ∀ x,
      dist ((D n).val u x) (E.val u x) + dist ((H n).val u x) (B.val u x) ≤ δ n)
    {f : ι → Lp ℝ p ν} {f₀ : Lp ℝ p ν} (hf : Tendsto f l (𝓝 f₀)) :
    Tendsto (fun n => transport m q pm (D n) (H n) p s t (f n))
      l (𝓝 (transport m q pm E B p s t f₀)) := by
  let hreg := regular
  let g (a b : Field) (i : Fin 6) : C(Point,Point) :=
    ⟨(lorentz (q i) a b (pm i)).run t s, ((lorentz (q i) a b (pm i)).differentiable _ _).continuous⟩
  rw [uIcc_comm] at close
  have c : Tendsto (fun n => g (D n) (H n)) l (𝓝 (g E B)) :=
    tendsto_pi_nhds.mpr fun i =>
      ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr fun _ _ =>
        (run_limit (q i) E B (pm i) lim close).tendstoUniformlyOn
  let G (w : Fin 6 → C(Point,Point)) : C(Phase,Phase) :=
    ⟨combine w, combine_cont.comp (continuous_const.prodMk continuous_id)⟩
  have cG := ContinuousMap.continuous_of_continuous_uncurry G combine_cont
  exact hf.compMeasurePreservingLp (cG.continuousAt.tendsto.comp c)
    (fun n => preserves m q pm (D n) (H n) t s) (preserves m q pm E B t s) hp

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphEnergyWave

/-! # Rescaling weak energy waves under a spatial dilation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.EnergyWave
open Set
open scoped RealInnerProductSpace

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (J : V →L[ℝ] H) (c : ℝ)

/-- The dilated wave in reference coordinates, with velocity measured
per unit of physical time. -/
structure ScaledSolution (L : ℝ) (x : V) (y : H) (u : ℝ → V) (v : ℝ → H) : Prop where
  u_zero : u 0 = x
  v_zero : v 0 = y
  cu : ContinuousOn u (Ici 0)
  cv : ContinuousOn v (Ici 0)
  du : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt (fun s => J (u s)) (v t) (Ici 0) t
  dv : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt (fun s => J.adjoint (v s))
    ((L^2)⁻¹ • (-u t + c • J.adjoint (J (u t)))) (Ici 0) t

variable {J c} {L : ℝ} {x : V} {y : H} {u f : ℝ → V} {v g : ℝ → H}

/-- Stretching time by the length ratio divides the acceleration by its square. -/
theorem Solution.scale (h : Solution J c x y u v) (pl : 0 < L) :
    ScaledSolution J c L x (L⁻¹ • y) (fun t => u (t/L)) (fun t => L⁻¹ • v (t/L)) := by
  have m : MapsTo (fun t => t / L) (Ici 0) (Ici 0) := fun _ ht => div_nonneg ht pl.le
  have d (t : ℝ) : HasDerivWithinAt (fun s => s / L) L⁻¹ (Ici 0) t := by
    simpa only [one_div] using ((hasDerivAt_id' t).div_const L).hasDerivWithinAt (s := Ici 0)
  refine ⟨by simp [h.u_zero],by simp [h.v_zero],h.cu.comp (by fun_prop) m,
    continuousOn_const.smul (h.cv.comp (by fun_prop) m),?_,?_⟩
  · intro t ht
    exact (h.du _ (m ht)).scomp t (d t) m
  · intro t ht
    have a := ((h.dv _ (m ht)).scomp t (d t) m).const_smul L⁻¹
    rw [smul_smul,← sq,inv_pow] at a
    simp only [map_smul]
    exact a

/-- Compressing physical time recovers the unit-scale weak equation. -/
theorem ScaledSolution.unscale (h : ScaledSolution J c L x y u v) (pl : 0 < L) :
    Solution J c x (L • y) (fun t => u (t*L)) (fun t => L • v (t*L)) := by
  have m : MapsTo (fun t => t * L) (Ici 0) (Ici 0) := fun _ ht => mul_nonneg ht pl.le
  have d (t : ℝ) : HasDerivWithinAt (fun s => s * L) L (Ici 0) t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const L).hasDerivWithinAt (s := Ici 0)
  refine ⟨by simp [h.u_zero],by simp [h.v_zero],h.cu.comp (by fun_prop) m,
    continuousOn_const.smul (h.cv.comp (by fun_prop) m),?_,?_⟩
  · intro t ht
    exact (h.du _ (m ht)).scomp t (d t) m
  · intro t ht
    have a := ((h.dv _ (m ht)).scomp t (d t) m).const_smul L
    rw [smul_smul,← sq,smul_inv_smul₀ (by positivity : L^2 ≠ 0)] at a
    simp only [map_smul]
    exact a

/-- Uniqueness for physical time on the closed positive half-line. -/
theorem ScaledSolution.unique (h : ScaledSolution J c L x y u v)
    (k : ScaledSolution J c L x y f g) (pl : 0 < L)
    (inj : Function.Injective J) (dense : DenseRange J) :
    EqOn u f (Ici 0) ∧ EqOn v g (Ici 0) := by
  obtain ⟨_,_,_,_,uniq⟩ := evolution J c inj dense x (L • y)
  obtain ⟨a,b⟩ := uniq _ _ (h.unscale pl)
  obtain ⟨d,e⟩ := uniq _ _ (k.unscale pl)
  constructor
  · intro t ht
    simpa only [div_mul_cancel₀ _ pl.ne'] using
      (a.symm.trans d) (show t / L ∈ Ici 0 from div_nonneg ht pl.le)
  · intro t ht
    apply (smul_right_injective H pl.ne')
    simpa only [div_mul_cancel₀ _ pl.ne'] using
      (b.symm.trans e) (show t / L ∈ Ici 0 from div_nonneg ht pl.le)

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.EnergyWave

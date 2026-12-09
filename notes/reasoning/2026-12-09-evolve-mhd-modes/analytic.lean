/- Companion to the coefficient search. Combine this fragment with context.lean and the
winning candidate using the replay command in README.md. -/
namespace PeriodicMHD

/-- Second derivative of a cosine at frequency k on a line, including arbitrary phase. -/
theorem wave_second (a k c x : ℝ) :
    deriv (deriv (fun t : ℝ => a * Real.cos (k*t+c))) x =
      -(k^2) * (a * Real.cos (k*x+c)) := by
  have phase (t : ℝ) : HasDerivAt (fun u : ℝ => k*u+c) k t := by
    simpa using ((hasDerivAt_id t).const_mul k).add_const c
  have first (t : ℝ) : deriv (fun u : ℝ => a*Real.cos (k*u+c)) t =
      (-(a*k)) * Real.sin (k*t+c) := by
    rw [((phase t).cos.const_mul a).deriv]
    ring
  rw [funext first, ((phase x).sin.const_mul (-(a*k))).deriv]
  ring

/-- One real Fourier wave and the sum of its two Cartesian second derivatives. -/
noncomputable def wave (k : FlowMode) (x y : ℝ) : ℝ :=
  k.amp * Real.cos (k.kx * x + k.ky * y)

noncomputable def lap (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (deriv (fun s => f s y)) x + deriv (deriv (fun t => f x t)) y

theorem wave_lap (k : FlowMode) (x y : ℝ) :
    lap (wave k) x y = -(k.radiusSq : ℝ) * wave k x y := by
  unfold lap wave
  rw [show (fun t : ℝ => (k.amp : ℝ) * Real.cos (k.kx * x + k.ky * t)) =
      (fun t : ℝ => (k.amp : ℝ) * Real.cos (k.ky * t + k.kx * x)) by
        funext t; rw [add_comm]]
  rw [wave_second, wave_second, add_comm ((k.ky : ℝ) * y)]
  unfold FlowMode.radiusSq
  push_cast
  ring

/-- The finite superposition of the real waves. -/
noncomputable def profile : List FlowMode → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | k :: ks, x, y => wave k x y + profile ks x y

theorem waveSmoothX (k : FlowMode) (y : ℝ) : ContDiff ℝ 2 (fun x => wave k x y) := by
  unfold wave
  fun_prop

theorem waveSmoothY (k : FlowMode) (x : ℝ) : ContDiff ℝ 2 (wave k x) := by
  unfold wave
  fun_prop

theorem profileSmoothX (ks : List FlowMode) (y : ℝ) :
    ContDiff ℝ 2 (fun x => profile ks x y) := by
  induction ks with
  | nil => exact contDiff_const
  | cons k ks ih => exact (waveSmoothX k y).add ih

theorem profileSmoothY (ks : List FlowMode) (x : ℝ) :
    ContDiff ℝ 2 (profile ks x) := by
  induction ks with
  | nil => exact contDiff_const
  | cons k ks ih => exact (waveSmoothY k x).add ih

theorem second_add {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    deriv (deriv (fun t => f t + g t)) x = deriv (deriv f) x + deriv (deriv g) x := by
  have d := hf.differentiable (by norm_num)
  have e := hg.differentiable (by norm_num)
  rw [show deriv (fun t => f t + g t) = fun t => deriv f t + deriv g t by
    funext t; exact deriv_add (d t) (e t)]
  exact deriv_add (hf.differentiable_deriv_two x) (hg.differentiable_deriv_two x)

theorem lap_cons (k : FlowMode) (ks : List FlowMode) (x y : ℝ) :
    lap (profile (k::ks)) x y = lap (wave k) x y + lap (profile ks) x y := by
  unfold lap
  change deriv (deriv (fun t => wave k t y + profile ks t y)) x +
      deriv (deriv (fun t => wave k x t + profile ks x t)) y = _
  rw [second_add (waveSmoothX k y) (profileSmoothX ks y),
      second_add (waveSmoothY k x) (profileSmoothY ks x)]
  ring

/-- Any common-shell candidate has a Laplacian proportional to its stream function. -/
theorem shell_eigen (ks : List FlowMode) (n : Int)
    (h : ∀ k ∈ ks, k.radiusSq = n) (x y : ℝ) :
    lap (profile ks) x y = -(n : ℝ) * profile ks x y := by
  induction ks with
  | nil => simp [lap, profile]
  | cons k ks ih =>
    rw [lap_cons, wave_lap, h k (by simp), ih (fun z hz => h z (by simp [hz]))]
    change _ = -(n : ℝ) * (wave k x y + profile ks x y)
    ring

/-- The planar Poisson bracket in Cartesian coordinates. -/
noncomputable def bracket (f g : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun s => f s y) x * deriv (g x) y - deriv (f x) y * deriv (fun s => g s y) x

theorem shell_bracket (ks : List FlowMode) (n : Int) (h : ∀ k ∈ ks, k.radiusSq = n)
    (x y : ℝ) : bracket (profile ks) (lap (profile ks)) x y = 0 := by
  have he : lap (profile ks) = fun s t => -(n : ℝ) * profile ks s t :=
    funext fun s => funext fun t => shell_eigen ks n h s t
  unfold bracket
  rw [he]
  rw [deriv_const_mul _ ((profileSmoothY ks x).differentiable (by norm_num) y),
    deriv_const_mul _ ((profileSmoothX ks y).differentiable (by norm_num) x)]
  ring

/-- The evolved six-direction stream function has zero physical bracket everywhere. -/
theorem winner_zero (x y : ℝ) : bracket (profile candidate) (lap (profile candidate)) x y = 0 := by
  apply shell_bracket candidate 25
  intro k hk
  simp [candidate] at hk
  rcases hk with h | h | h | h | h | h <;> subst k <;> rfl

/-- The magnetic force on a horizontal component has the pressure primitive t² n ψ² / 2. -/
theorem shell_pressure {v : ℝ → ℝ} {x : ℝ} (d : DifferentiableAt ℝ v x)
    (t n : ℝ) :
    deriv (fun s => t^2 * n / 2 * v s ^ 2) x =
      -(t^2) * (-(n * v x)) * deriv v x := by
  have e := ((d.hasDerivAt.pow 2).const_mul (t^2 * n / 2)).deriv
  simp only [Pi.pow_apply] at e
  rw [e]
  ring

/-- The six-direction winner saturates the declared objective for every feasible list. -/
theorem score_bound (modes : List FlowMode) (h : modes.length ≤ 6) : modeScore modes ≤ 600 := by
  exact (Nat.div_le_self _ _).trans (by omega)

theorem feasible_score_bound (modes : List FlowMode) (h : modeListOK modes = true) :
    modeScore modes ≤ 600 := by
  apply score_bound
  simp [modeListOK] at h
  exact h.1.1.2

end PeriodicMHD

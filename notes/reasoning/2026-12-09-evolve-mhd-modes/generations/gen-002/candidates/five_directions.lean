-- evolve: parents = gen-001/paired_twentyfive, gen-001/shell25_axis
-- evolve: strategy = union on shell twenty-five
def candidate : List FlowMode := [⟨3, 4, 1⟩, ⟨4, 3, 1⟩, ⟨3, -4, 1⟩, ⟨4, -3, 1⟩, ⟨0, 5, 1⟩]
theorem feasible : modeListOK candidate = true := by rfl
theorem defect_value : coeffDefect candidate = 0 := by rfl
theorem score_value : modeScore candidate = 500 := by rfl

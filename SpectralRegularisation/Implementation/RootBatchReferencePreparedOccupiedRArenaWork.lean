module

public import SpectralRegularisation.Implementation.RootBatchOccupiedRFreshPreparationWork
public import SpectralRegularisation.Implementation.RootBatchOccupiedRPreparationWork
public import SpectralRegularisation.Implementation.RootAssemblyRStoredPlaneRangesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
namespace NLARootBatch.TriangularPreparation
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLARootBatch.Packed NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups
  NLARootBatch.OccupiedGroups

theorem prepare_occupied_r_fresh_with_arena {n : ℕ} (levels : Fin n → ℕ) (g : Fin (groupCount levels))
    (left : Bool) (a : MachineState) (pc : a.pc = 0) (n2 : 2 ≤ n)
    (current : a.indices 181220 = g.val) (dim : a.indices 133020 = n)
    (row : StoredRun levels (a.indices 180013) g a.memory)
    (rows : height levels g ≤ n) (width : runStart levels g+groupSize levels g ≤ n)
    (live : a.indices (rowMajorRPort left)+2*(n*n) ≤ a.indices 31)
    (budget : (2*n)^4 ≤ 2^(2^groupLevel levels g)) (R : ℕ → ℕ → ℂ)
    (input : ∀ i<height levels g, ∀ j<groupSize levels g,
      NLAPolynomialDegree.readComplex a.memory (a.indices (rowMajorRPort left))
        (i*n+runStart levels g+j) = R i (runStart levels g+j))
    (bound : ∀ i<height levels g, ∀ j<groupSize levels g, ‖R i (runStart levels g+j)‖ ≤ 4) :
    ∃ t f, execute (prepareOccupiedR left) t a = some f ∧ Halted (prepareOccupiedR left) f ∧
      t ≤ directoryReadUpper levels g+
        (height levels g*(12*groupSize levels g+16)+18*(height levels g*groupSize levels g)+
        2*(height levels g*groupSize levels g*(7*(26*(2^groupLevel levels g))+26)+
          4*height levels g+groupSize levels g*(15*height levels g+12)+34)+
        9*(2^groupLevel levels g)+3*height levels g+119)+4 ∧
      ResidentR f n (2^groupLevel levels g) (height levels g) (groupSize levels g)
        (fun p i j => complexPlane p (R i (runStart levels g+j)/4)) ∧
      (∀ x, x<a.indices 31 → f.memory x = a.memory x) ∧
      (∀ k, 178214 ≤ k → k ∉ [181221,181222,181223,181224,183010,183045] →
        f.indices k = a.indices k) ∧
      (∀ k, 178207 ≤ k → f.registers k = a.registers k) ∧
      f.indices 31≤a.indices 31+10*(n+1)^2 ∧ a.indices 31 ≤ f.indices 31 ∧
      (∀ p, a.indices 31 ≤ f.indices (nextColumn p) ∧ a.indices 31 ≤ f.indices (nextBias p)) := by
  obtain ⟨u,c,decode,decodeHalt,_,start,size,bits,ht,_,mem,ix,reals,readClock⟩ :=
    read_occupied_directory levels g a pc current row
  let c0 := {c with pc := 0}
  obtain ⟨setup,setupHalt,_⟩ := program_correct (occupiedRSource left) c0 rfl
  let d := {run (occupiedRSource left) c0 with pc := 0}
  have source : d.indices 133023 = a.indices (rowMajorRPort left) := by
    have kept : c.indices (rowMajorRPort left) = a.indices (rowMajorRPort left) := by
      apply ix <;> cases left <;> decide
    cases left <;> simp [d,c0,run,occupiedRSource,rowMajorRPort,applyAssignment,destination,value] at kept ⊢ <;> exact kept
  have arg (k : ℕ) (notScratch : k ≠ 183045) (notPtr : k ≠ 133023)
      (low : 5 ≤ k) (outside : k ∉ [181221,181222,181223,181224,133005,133024,133022,132702,133021,183010]) :
      d.indices k = a.indices k := by
    have header : d.indices k = c.indices k := by
      simp [d,c0,run,occupiedRSource,applyAssignment,destination,value,
        Function.update_of_ne notScratch,Function.update_of_ne notPtr]
    exact header.trans (ix k low outside)
  have header (k : ℕ) (notScratch : k ≠ 183045) (notPtr : k ≠ 133023) : d.indices k = c.indices k := by
    simp [d,c0,run,occupiedRSource,applyAssignment,destination,value,
      Function.update_of_ne notScratch,Function.update_of_ne notPtr]
  have memory : d.memory = a.memory := (run_memory _ _).trans mem
  have top : d.indices 31 = a.indices 31 := arg _ (by decide) (by decide) (by decide) (by decide)
  obtain ⟨v,f,pack,packHalt,clock,resident,old,high,realHigh,locations⟩ := prepare_resident_r_locations d rfl n
    (height levels g) (groupSize levels g) (runStart levels g) (a.indices (rowMajorRPort left)) (2^groupLevel levels g)
    ((arg _ (by decide) (by decide) (by decide) (by decide)).trans dim)
    ((header _ (by decide) (by decide)).trans ht) ((header _ (by decide) (by decide)).trans size)
    ((header _ (by decide) (by decide)).trans start) source
    ((header _ (by decide) (by decide)).trans bits) rows width (by rw [top]; exact live) n2 budget R
    (by simpa only [memory] using input) bound
  have area:f.indices 31≤a.indices 31+10*(n+1)^2:=by
    have boundWidth:groupSize levels g≤n:=by omega
    have prod:=Nat.mul_le_mul rows boundWidth
    have ht:=locations.frontier
    rw [top] at ht; rw [ht];nlinarith only [width,rows,boundWidth,prod,Nat.zero_le n,Nat.zero_le (n^2)]
  have fresh := resident_locations_fresh locations
  rw [top] at fresh
  have tailRun := execute_sequence _ _ _ _ _ _ _ setup setupHalt pack
  have totalRun := execute_sequence _ _ _ _ _ _ _ decode decodeHalt tailRun
  refine ⟨_,_,totalRun,halted_sequence _ _ _ (halted_sequence _ _ _ packHalt),?_,
    ⟨resident.count,resident.height,resident.bits,resident.mesh,resident.limit,resident.radix,resident.place,
      resident.positive,resident.small,resident.budget,resident.bounds,resident.cs,resident.bs,resident.data⟩,?_,?_,?_,area,fresh⟩
  · change u+1+(2+1+v) ≤ _
    unfold directoryReadUpper
    omega
  · intro x hx; exact (old x (by rw [top]; exact hx)).trans (congrFun memory x)
  · intro k large outside
    apply (high k large).trans (arg k ?_ (by omega) (by omega) ?_)
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at outside; tauto
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at outside ⊢; omega
  · intro k large
    exact (realHigh k large).trans ((congrFun (run_reals (occupiedRSource left) c0) k).trans (reals k (by omega)))

end NLARootBatch.TriangularPreparation
end

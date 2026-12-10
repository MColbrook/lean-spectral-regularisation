module

/- Attributed source port of CauchyDenseArgumentsWork; original pinned source SHA256 93e63e25fc5b5c6e6417982d66cbc3ed8799a3a719913df3c21d1302d9e7bdae. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.CauchyDenseSetupWork
public import SpectralRegularisation.Implementation.OrdinaryRectangularTransposeDataWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQQuotientSetupWork

@[expose] public section

namespace NLAFFTClientCauchyDenseArguments
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLACauchyDenseLayout NLACauchyDenseSetup

def uTransposeArguments : List Assignment := [.add 3200 50000 50999,.add 3201 50001 50999,.add 3202 50005 50999,.add 3203 50020 50999]

def bTransposeArguments : List Assignment := [.add 3200 50000 50999,.add 3201 50002 50999,.add 3202 50007 50999,.add 3203 50021 50999]

def leftArguments : List Assignment := [.add 0 50001 50999,.add 1 50000 50999,.add 15 50003 50999,.add 16 50020 50999,.add 17 50022 50999,.add 18 50030 50999]

def rightArguments : List Assignment := [.add 0 50001 50999,.add 1 50000 50999,.add 15 50004 50999,.add 16 50006 50999,.add 17 50023 50999,.add 18 50030 50999]

def rhsArguments : List Assignment := [.add 0 50002 50999,.add 1 50000 50999,.add 15 50004 50999,.add 16 50021 50999,.add 17 50024 50999,.add 18 50030 50999]

def QArguments : List Assignment := [.add 0 50000 50999,.add 15 50004 50999,.add 16 50025 50999,.add 17 50030 50999]

def remainderArguments : List Assignment := [.add 0 50000 50999,.add 1 50001 50999,.add 2 50002 50999,.add 15 50025 50999,.add 16 50022 50999,.add 17 50023 50999,.add 18 50024 50999,.add 19 50030 50999]

def evaluationArguments : List Assignment := [.add 0 50002 50999,.add 1 50031 50999,.add 2 50000 50999,.add 15 50026 50999,.add 16 50003 50999,.add 17 50027 50999,.add 18 50030 50999]

def denominatorArguments : List Assignment := [.add 0 50000 50997,.add 1 50000 50999,.add 15 50025 50999,.add 16 50003 50999,.add 17 50028 50999,.add 18 50030 50999]

def quotientArguments : List Assignment := [.add 0 50002 50999,.add 1 50000 50999,.add 15 50027 50999,.add 16 50028 50999,.add 17 50029 50999,.add 18 50030 50999]

def outputArguments : List Assignment := [.add 3200 50002 50999,.add 3201 50000 50999,.add 3202 50029 50999,.add 3203 50008 50999]

def copyDownArguments : List Assignment :=
 [.add 50031 2 50999,.mul 0 50002 50031,.mul 0 0 50998,.add 16 50026 50999]
def argumentLists : List (List Assignment) := [uTransposeArguments,bTransposeArguments,leftArguments,rightArguments,rhsArguments,QArguments,remainderArguments,evaluationArguments,denominatorArguments,quotientArguments,outputArguments]

theorem arguments_destinations : ∀ xs∈argumentLists,∀ a∈xs,destination a<50000 := by
 simp [argumentLists,uTransposeArguments,bTransposeArguments,leftArguments,rightArguments,rhsArguments,QArguments,remainderArguments,evaluationArguments,denominatorArguments,quotientArguments,outputArguments,destination]

theorem arguments_high (xs : List Assignment) (hx : xs∈argumentLists)
 (s : MachineState) (i : ℕ) (hi : 50000 ≤ i) : (run xs s).indices i=s.indices i := by
 apply run_index_outside
 intro a ha
 have h:=arguments_destinations xs hx a ha
 omega

theorem cached_transfer (n w r a b U V B output base : ℕ) (s t : MachineState)
 (h : Cached n w r a b U V B output base s)
 (hi : ∀ i,50000 ≤ i → t.indices i=s.indices i) : Cached n w r a b U V B output base t := by
 constructor
 · exact (hi _ (by decide)).trans h.count
 · exact (hi _ (by decide)).trans h.width
 · exact (hi _ (by decide)).trans h.rhsCount
 · exact (hi _ (by decide)).trans h.aBase
 · exact (hi _ (by decide)).trans h.bBase
 · exact (hi _ (by decide)).trans h.UBase
 · exact (hi _ (by decide)).trans h.VBase
 · exact (hi _ (by decide)).trans h.BBase
 · exact (hi _ (by decide)).trans h.outputBase
 · exact (hi _ (by decide)).trans h.base_eq
 · exact (hi _ (by decide)).trans h.uTransposed
 · exact (hi _ (by decide)).trans h.bTransposed
 · exact (hi _ (by decide)).trans h.left
 · exact (hi _ (by decide)).trans h.right
 · exact (hi _ (by decide)).trans h.rhs
 · exact (hi _ (by decide)).trans h.Q
 · exact (hi _ (by decide)).trans h.coefficients
 · exact (hi _ (by decide)).trans h.values
 · exact (hi _ (by decide)).trans h.denominators
 · exact (hi _ (by decide)).trans h.quotients
 · exact (hi _ (by decide)).trans h.arena
 · exact (hi _ (by decide)).trans h.zero
 · exact (hi _ (by decide)).trans h.one
 · exact (hi _ (by decide)).trans h.two

theorem arguments_cached (xs : List Assignment) (hx : xs∈argumentLists)
 (n w r a b U V B output base : ℕ) (s : MachineState)
 (h : Cached n w r a b U V B output base s) : Cached n w r a b U V B output base (run xs s) :=
 cached_transfer n w r a b U V B output base s (run xs s) h (arguments_high xs hx s)

theorem uTransposeArguments_values (n w r a b U V B output base : ℕ) (s : MachineState)
 (h : Cached n w r a b U V B output base s) :
(run uTransposeArguments s).indices 3200=n ∧ (run uTransposeArguments s).indices 3201=w ∧ (run uTransposeArguments s).indices 3202=U ∧ (run uTransposeArguments s).indices 3203=uTranspose n w r base := by
 simp [uTransposeArguments,run,applyAssignment,destination,value,h.count,h.width,h.rhsCount,h.aBase,h.bBase,h.UBase,h.VBase,h.BBase,h.outputBase,h.base_eq,h.uTransposed,h.bTransposed,h.left,h.right,h.rhs,h.Q,h.coefficients,h.values,h.denominators,h.quotients,h.arena,h.zero,h.one,h.two]

theorem bTransposeArguments_values (n w r a b U V B output base : ℕ) (s : MachineState)
 (h : Cached n w r a b U V B output base s) :
(run bTransposeArguments s).indices 3200=n ∧ (run bTransposeArguments s).indices 3201=r ∧ (run bTransposeArguments s).indices 3202=B ∧ (run bTransposeArguments s).indices 3203=bTranspose n w r base := by
 simp [bTransposeArguments,run,applyAssignment,destination,value,h.count,h.width,h.rhsCount,h.aBase,h.bBase,h.UBase,h.VBase,h.BBase,h.outputBase,h.base_eq,h.uTransposed,h.bTransposed,h.left,h.right,h.rhs,h.Q,h.coefficients,h.values,h.denominators,h.quotients,h.arena,h.zero,h.one,h.two]

theorem leftArguments_values (n w r a b U V B output base : ℕ) (s : MachineState)
 (h : Cached n w r a b U V B output base s) :
(run leftArguments s).indices 0=w ∧ (run leftArguments s).indices 1=n ∧ (run leftArguments s).indices 15=a ∧ (run leftArguments s).indices 16=uTranspose n w r base ∧ (run leftArguments s).indices 17=leftPolynomial n w r base ∧ (run leftArguments s).indices 18=stageArena n w r base := by
 simp [leftArguments,run,applyAssignment,destination,value,h.count,h.width,h.rhsCount,h.aBase,h.bBase,h.UBase,h.VBase,h.BBase,h.outputBase,h.base_eq,h.uTransposed,h.bTransposed,h.left,h.right,h.rhs,h.Q,h.coefficients,h.values,h.denominators,h.quotients,h.arena,h.zero,h.one,h.two]

theorem rightArguments_values (n w r a b U V B output base : ℕ) (s : MachineState)
 (h : Cached n w r a b U V B output base s) :
(run rightArguments s).indices 0=w ∧ (run rightArguments s).indices 1=n ∧ (run rightArguments s).indices 15=b ∧ (run rightArguments s).indices 16=V ∧ (run rightArguments s).indices 17=rightPolynomial n w r base ∧ (run rightArguments s).indices 18=stageArena n w r base := by
 simp [rightArguments,run,applyAssignment,destination,value,h.count,h.width,h.rhsCount,h.aBase,h.bBase,h.UBase,h.VBase,h.BBase,h.outputBase,h.base_eq,h.uTransposed,h.bTransposed,h.left,h.right,h.rhs,h.Q,h.coefficients,h.values,h.denominators,h.quotients,h.arena,h.zero,h.one,h.two]

theorem rhsArguments_values (n w r a b U V B output base : ℕ) (s : MachineState)
 (h : Cached n w r a b U V B output base s) :
(run rhsArguments s).indices 0=r ∧ (run rhsArguments s).indices 1=n ∧ (run rhsArguments s).indices 15=b ∧ (run rhsArguments s).indices 16=bTranspose n w r base ∧ (run rhsArguments s).indices 17=rhsPolynomial n w r base ∧ (run rhsArguments s).indices 18=stageArena n w r base := by
 simp [rhsArguments,run,applyAssignment,destination,value,h.count,h.width,h.rhsCount,h.aBase,h.bBase,h.UBase,h.VBase,h.BBase,h.outputBase,h.base_eq,h.uTransposed,h.bTransposed,h.left,h.right,h.rhs,h.Q,h.coefficients,h.values,h.denominators,h.quotients,h.arena,h.zero,h.one,h.two]

theorem QArguments_values (n w r a b U V B output base : ℕ) (s : MachineState)
 (h : Cached n w r a b U V B output base s) :
(run QArguments s).indices 0=n ∧ (run QArguments s).indices 15=b ∧ (run QArguments s).indices 16=nodePolynomial n w r base ∧ (run QArguments s).indices 17=stageArena n w r base := by
 simp [QArguments,run,applyAssignment,destination,value,h.count,h.width,h.rhsCount,h.aBase,h.bBase,h.UBase,h.VBase,h.BBase,h.outputBase,h.base_eq,h.uTransposed,h.bTransposed,h.left,h.right,h.rhs,h.Q,h.coefficients,h.values,h.denominators,h.quotients,h.arena,h.zero,h.one,h.two]

theorem remainderArguments_values (n w r a b U V B output base : ℕ) (s : MachineState)
 (h : Cached n w r a b U V B output base s) :
(run remainderArguments s).indices 0=n ∧ (run remainderArguments s).indices 1=w ∧ (run remainderArguments s).indices 2=r ∧ (run remainderArguments s).indices 15=nodePolynomial n w r base ∧ (run remainderArguments s).indices 16=leftPolynomial n w r base ∧ (run remainderArguments s).indices 17=rightPolynomial n w r base ∧ (run remainderArguments s).indices 18=rhsPolynomial n w r base ∧ (run remainderArguments s).indices 19=stageArena n w r base := by
 simp [remainderArguments,run,applyAssignment,destination,value,h.count,h.width,h.rhsCount,h.aBase,h.bBase,h.UBase,h.VBase,h.BBase,h.outputBase,h.base_eq,h.uTransposed,h.bTransposed,h.left,h.right,h.rhs,h.Q,h.coefficients,h.values,h.denominators,h.quotients,h.arena,h.zero,h.one,h.two]

theorem evaluationArguments_values (n w r a b U V B output base : ℕ) (S : ℕ) (s : MachineState)
 (h : Cached n w r a b U V B output base s) (hS : s.indices 50031=S) :
(run evaluationArguments s).indices 0=r ∧ (run evaluationArguments s).indices 1=S ∧ (run evaluationArguments s).indices 2=n ∧ (run evaluationArguments s).indices 15=remainderCoefficients n w r base ∧ (run evaluationArguments s).indices 16=a ∧ (run evaluationArguments s).indices 17=remainderValues n w r base ∧ (run evaluationArguments s).indices 18=stageArena n w r base := by
 simp [evaluationArguments,run,applyAssignment,destination,value,h.count,h.width,h.rhsCount,h.aBase,h.bBase,h.UBase,h.VBase,h.BBase,h.outputBase,h.base_eq,h.uTransposed,h.bTransposed,h.left,h.right,h.rhs,h.Q,h.coefficients,h.values,h.denominators,h.quotients,h.arena,h.zero,h.one,h.two,hS]

theorem denominatorArguments_values (n w r a b U V B output base : ℕ) (s : MachineState)
 (h : Cached n w r a b U V B output base s) :
(run denominatorArguments s).indices 0=n+1 ∧ (run denominatorArguments s).indices 1=n ∧ (run denominatorArguments s).indices 15=nodePolynomial n w r base ∧ (run denominatorArguments s).indices 16=a ∧ (run denominatorArguments s).indices 17=denominatorValues n w r base ∧ (run denominatorArguments s).indices 18=stageArena n w r base := by
 simp [denominatorArguments,run,applyAssignment,destination,value,h.count,h.width,h.rhsCount,h.aBase,h.bBase,h.UBase,h.VBase,h.BBase,h.outputBase,h.base_eq,h.uTransposed,h.bTransposed,h.left,h.right,h.rhs,h.Q,h.coefficients,h.values,h.denominators,h.quotients,h.arena,h.zero,h.one,h.two]

theorem quotientArguments_values (n w r a b U V B output base : ℕ) (s : MachineState)
 (h : Cached n w r a b U V B output base s) :
(run quotientArguments s).indices 0=r ∧ (run quotientArguments s).indices 1=n ∧ (run quotientArguments s).indices 15=remainderValues n w r base ∧ (run quotientArguments s).indices 16=denominatorValues n w r base ∧ (run quotientArguments s).indices 17=quotientValues n w r base ∧ (run quotientArguments s).indices 18=stageArena n w r base := by
 simp [quotientArguments,run,applyAssignment,destination,value,h.count,h.width,h.rhsCount,h.aBase,h.bBase,h.UBase,h.VBase,h.BBase,h.outputBase,h.base_eq,h.uTransposed,h.bTransposed,h.left,h.right,h.rhs,h.Q,h.coefficients,h.values,h.denominators,h.quotients,h.arena,h.zero,h.one,h.two]

theorem outputArguments_values (n w r a b U V B output base : ℕ) (s : MachineState)
 (h : Cached n w r a b U V B output base s) :
(run outputArguments s).indices 3200=r ∧ (run outputArguments s).indices 3201=n ∧ (run outputArguments s).indices 3202=quotientValues n w r base ∧ (run outputArguments s).indices 3203=output := by
 simp [outputArguments,run,applyAssignment,destination,value,h.count,h.width,h.rhsCount,h.aBase,h.bBase,h.UBase,h.VBase,h.BBase,h.outputBase,h.base_eq,h.uTransposed,h.bTransposed,h.left,h.right,h.rhs,h.Q,h.coefficients,h.values,h.denominators,h.quotients,h.arena,h.zero,h.one,h.two]

end NLAFFTClientCauchyDenseArguments

module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdBranchWork
public import SpectralRegularisation.Implementation.ToomPolynomialDivisionMachineWork

@[expose] public section

/-! Charged ordinary-coefficient Euclidean division after an HGCD return.
The actual nonmonic Newton division preserves the parent scalar weight by
two explicit copies in each direction. Relative quotient/remainder pointers
and the fresh arena frontier are computed by ordinary index instructions. -/

noncomputable section
set_option maxRecDepth 32768
namespace NLAPolynomialEuclideanDivision

open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree
open NLAPolynomialFirstReturn (sequence sequence_execute)
open NLAResultantScalarFactorMachine (word)

def saveProgram : Program := [.copy 40 32 1,.copy 41 33 2,.halt]
def saveResult (s : MachineState) : MachineState :=
  {s with pc := 2,registers := Function.update (Function.update s.registers 40 (s.registers 32)) 41 (s.registers 33)}
def restoreProgram : Program := [.copy 32 40 1,.copy 33 41 2,.halt]
def restoreResult (s : MachineState) : MachineState :=
  {s with pc := 2,registers := Function.update (Function.update s.registers 32 (s.registers 40)) 33 (s.registers 41)}

def arguments : List Assignment := [
  .literal 1540 0,.add 1041 1513 1540,.add 1045 1514 1540,
  .add 1040 1600 1517,.add 1044 1600 1518,.add 1047 1600 1601]

def finishAssignments (k : ℕ) : List Assignment := [
  .literal 1542 4,.literal 1543 (10+67*k),
  .mul 1526 1514 1542,.add 1526 1064 1526,.sub 1526 1526 1600,
  .add 1527 1513 1540,
  .add 1524 1024 1024,.add 1524 1026 1524,.sub 1524 1524 1600,
  .add 1525 1024 1540,
  .add 1544 1513 1513,.mul 1545 1514 1542,.add 1544 1544 1545,
  .mul 1545 1543 1024,.add 1544 1544 1545,.add 1544 1064 1544,
  .sub 1601 1544 1600]

def euclideanProgram (k : ℕ) : Program := sequence saveProgram
  (sequence (program arguments)
    (sequence (NLAFastPolynomialDivisionMachine.divisionProgram (NLAToomRootProgram.rootProgram k))
      (sequence restoreProgram (program (finishAssignments k)))))

theorem saveProgram_correct (s : MachineState) (hpc : s.pc = 0) :
    execute saveProgram 2 s = some (saveResult s) ∧ Halted saveProgram (saveResult s) := by
  constructor
  · simp [execute,step,saveProgram,saveResult,hpc]
  · rfl

theorem restoreProgram_correct (s : MachineState) (hpc : s.pc = 0) :
    execute restoreProgram 2 s = some (restoreResult s) ∧ Halted restoreProgram (restoreResult s) := by
  constructor
  · simp [execute,step,restoreProgram,restoreResult,hpc]
  · rfl

theorem saveResult_values (s : MachineState) :
    (saveResult s).registers 40 = s.registers 32 ∧ (saveResult s).registers 41 = s.registers 33 := by
  simp [saveResult]

theorem saveResult_frame (s : MachineState) (i : ℕ) (h40 : i ≠ 40) (h41 : i ≠ 41) :
    (saveResult s).registers i = s.registers i := by
  simp [saveResult,Function.update_of_ne h40,Function.update_of_ne h41]

theorem restoreResult_frame (s : MachineState) (i : ℕ) (h32 : i ≠ 32) (h33 : i ≠ 33) :
    (restoreResult s).registers i = s.registers i := by
  simp [restoreResult,Function.update_of_ne h32,Function.update_of_ne h33]

theorem arguments_values (s : MachineState) :
    (run arguments s).indices 1041 = s.indices 1513 ∧
    (run arguments s).indices 1045 = s.indices 1514 ∧
    (run arguments s).indices 1040 = s.indices 1600+s.indices 1517 ∧
    (run arguments s).indices 1044 = s.indices 1600+s.indices 1518 ∧
    (run arguments s).indices 1047 = s.indices 1600+s.indices 1601 ∧
    (run arguments s).indices 1540 = 0 := by
  simp [run,applyAssignment,value,destination,arguments]

theorem arguments_frame (s : MachineState) (i : ℕ) (hi : 1065 ≤ i) (hne : i ≠ 1540) :
    (run arguments s).indices i = s.indices i := by
  apply run_index_outside
  simp [arguments,destination]
  omega

theorem finishAssignments_values (k N M P wb B arena : ℕ) (s : MachineState)
    (hN : s.indices 1513 = N) (hM : s.indices 1514 = M) (hP : s.indices 1024 = P)
    (hWb : s.indices 1026 = wb) (hB : s.indices 1064 = B)
    (hArena : s.indices 1600 = arena) (hZero : s.indices 1540 = 0) :
    (run (finishAssignments k) s).indices 1524 = wb+2*P-arena ∧
    (run (finishAssignments k) s).indices 1525 = P ∧
    (run (finishAssignments k) s).indices 1526 = B+4*M-arena ∧
    (run (finishAssignments k) s).indices 1527 = N ∧
    (run (finishAssignments k) s).indices 1601 = B+4*M+2*N+(10+67*k)*P-arena := by
  simp [run,applyAssignment,value,destination,finishAssignments,hN,hM,hP,hWb,hB,hArena,hZero,
    Nat.mul_comm]
  omega

theorem finishAssignments_frame (k : ℕ) (s : MachineState) (i : ℕ)
    (h24 : i ≠ 1524) (h25 : i ≠ 1525) (h26 : i ≠ 1526) (h27 : i ≠ 1527)
    (h42 : i ≠ 1542) (h43 : i ≠ 1543) (h44 : i ≠ 1544) (h45 : i ≠ 1545) (h01 : i ≠ 1601) :
    (run (finishAssignments k) s).indices i = s.indices i := by
  apply run_index_outside
  simp [finishAssignments,destination]
  omega

theorem euclideanProgram_length (k : ℕ) : (euclideanProgram k).length =
    815+4*(NLAToomRootProgram.rootProgram k).length := by
  simp [euclideanProgram,NLAPolynomialFirstReturn.sequence_length,program_length,arguments,
    finishAssignments,saveProgram,restoreProgram,NLAFastPolynomialDivisionMachine.divisionProgram_length]
  omega

theorem euclideanProgram_correct (k N arena cRel dRel frontier : ℕ) (hk : 2 ≤ k)
    (C D : Polynomial ℂ) (hD : D ≠ 0) (hDegreeC : C.degree < (N : WithBot ℕ))
    (hBeforeC : cRel+2*N ≤ frontier)
    (hBeforeD : dRel+2*(D.natDegree+1) ≤ frontier)
    (initial : MachineState) (hpc : initial.pc = 0)
    (hCountC : initial.indices 1513 = N) (hCountD : initial.indices 1514 = D.natDegree+1)
    (hArena : initial.indices 1600 = arena) (hCRel : initial.indices 1517 = cRel)
    (hDRel : initial.indices 1518 = dRel) (hFrontier : initial.indices 1601 = frontier)
    (hCWords : ∀ i < N, readComplex initial.memory (arena+cRel) i = C.coeff i)
    (hDWords : ∀ i < D.natDegree+1, readComplex initial.memory (arena+dRel) i = D.coeff i) :
    let M := D.natDegree+1
    let L := N-D.natDegree
    let P := NLATruncatedReciprocalMachine.workCapacity M L
    let K := Nat.clog 2 (max M L)
    let qRel := frontier+4*M+2*N+2*P
    let rRel := frontier+4*M
    let newFrontier := frontier+4*M+2*N+(10+67*k)*P
    ∃ ticks final, execute (euclideanProgram k) ticks initial = some final ∧ Halted (euclideanProgram k) final ∧
      final.pc = 814+4*(NLAToomRootProgram.rootProgram k).length ∧
      final.indices 1524 = qRel ∧ final.indices 1525 = P ∧
      final.indices 1526 = rRel ∧ final.indices 1527 = N ∧ final.indices 1601 = newFrontier ∧
      M ≤ P ∧ L ≤ P ∧ 0 < P ∧ P < 2*max 1 (max M L) ∧
      (∀ i < P, readComplex final.memory (arena+qRel) i = (C/D).coeff i) ∧
      (∀ i < N, readComplex final.memory (arena+rRel) i = (C%D).coeff i) ∧
      word final 32 33 = word initial 32 33 ∧
      (∀ x, x < arena+frontier ∨ arena+newFrontier ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 1500 ≤ i → i ≠ 1524 → i ≠ 1525 → i ≠ 1526 → i ≠ 1527 → i ≠ 1540 →
        i ≠ 1542 → i ≠ 1543 → i ≠ 1544 → i ≠ 1545 → i ≠ 1601 → final.indices i = initial.indices i) ∧
      (∀ i, 34 ≤ i → i ≠ 40 → i ≠ 41 → final.registers i = initial.registers i) ∧
      ticks ≤ K*(2*NLAToomRootExecution.rootClock k P+48*P+102)+2*NLAToomRootExecution.rootClock k P+
        113*P+52*N+11*L+72*M+3*K+479 := by
  dsimp only
  let M := D.natDegree+1
  let L := N-D.natDegree
  let P := NLATruncatedReciprocalMachine.workCapacity M L
  let K := Nat.clog 2 (max M L)
  let B := arena+frontier
  let wb := B+4*M+2*N
  let saved := saveResult initial
  let ready := run arguments {saved with pc := 0}
  have normalized : (NLAComplexPolynomialScale.scaledPolynomial D D.leadingCoeff).natDegree = D.natDegree :=
    natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hD))
  have degreeD : D.degree < ((D.natDegree+1 : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hD]
    exact_mod_cast Nat.lt_succ_self D.natDegree
  obtain ⟨argN,argM,argC,argD,argB,argZero⟩ := arguments_values {saved with pc := 0}
  have setupMem : ready.memory = initial.memory := by simp [ready,saved,saveResult,run_memory]
  have divCorrect := NLAToomPolynomialDivisionMachine.divisionProgram_correct k hk N M (arena+cRel) (arena+dRel) B
    (by dsimp [B];omega) (by dsimp [B,M];omega) C D hD hDegreeC degreeD
    {ready with pc := 0} rfl
    (by change ready.indices 1041 = N;exact argN.trans hCountC)
    (by change ready.indices 1045 = M;exact argM.trans hCountD)
    (by change ready.indices 1040 = arena+cRel;exact argC.trans (by change initial.indices 1600+initial.indices 1517 = _;rw [hArena,hCRel]))
    (by change ready.indices 1044 = arena+dRel;exact argD.trans (by change initial.indices 1600+initial.indices 1518 = _;rw [hArena,hDRel]))
    (by change ready.indices 1047 = B;exact argB.trans (by change initial.indices 1600+initial.indices 1601 = _;rw [hArena,hFrontier]))
    (by intro i hi;change readComplex ready.memory (arena+cRel) i = _;rw [setupMem];exact hCWords i hi)
    (by intro i hi;change readComplex ready.memory (arena+dRel) i = _;rw [setupMem];exact hDWords i hi)
  dsimp only at divCorrect
  simp only [normalized] at divCorrect
  simp only [show D.natDegree+1 = M from rfl,show N-D.natDegree = L from rfl,
    show NLATruncatedReciprocalMachine.workCapacity M L = P from rfl,
    show Nat.clog 2 (max M L) = K from rfl] at divCorrect
  obtain ⟨td,v,ed,sd,pcD,inputsD,capD,wbD,boundM,mp,lp,posP,upperP,coeffQ,coeffR,memD,ixD,regD,costD⟩ := divCorrect
  have frameV (i : ℕ) (hi : 1500 ≤ i) (hne : i ≠ 1540) : v.indices i = initial.indices i := by
    exact (ixD i (by omega)).trans (arguments_frame {saved with pc := 0} i (by omega) hne)
  have nV : v.indices 1513 = N := (frameV _ (by decide) (by decide)).trans hCountC
  have mV : v.indices 1514 = M := (frameV _ (by decide) (by decide)).trans hCountD
  have aV : v.indices 1600 = arena := (frameV _ (by decide) (by decide)).trans hArena
  have zV : v.indices 1540 = 0 := (ixD _ (by decide)).trans argZero
  let restored := restoreResult {v with pc := 0}
  let result := run (finishAssignments k) {restored with pc := 0}
  obtain ⟨qF,capF,rF,nF,endF⟩ := finishAssignments_values k N M P wb B arena {restored with pc := 0}
    nV mV capD (wbD.trans (by dsimp [wb];omega)) inputsD.workspace aV zV
  obtain ⟨ef,sf,pcF⟩ := program_correct (finishAssignments k) {restored with pc := 0} rfl
  obtain ⟨er,sr⟩ := restoreProgram_correct {v with pc := 0} rfl
  obtain ⟨es,ss⟩ := saveProgram_correct initial hpc
  obtain ⟨ea,sa,pcA⟩ := program_correct arguments {saved with pc := 0} rfl
  have lastStage := sequence_execute restoreProgram (program (finishAssignments k)) 2 17
    {v with pc := 0} restored result er sr ef sf
  have divisionStage := sequence_execute (NLAFastPolynomialDivisionMachine.divisionProgram (NLAToomRootProgram.rootProgram k))
    (sequence restoreProgram (program (finishAssignments k))) td (2+1+17)
    {ready with pc := 0} v (relocateState restoreProgram.length result) ed sd lastStage.1 lastStage.2
  have argumentStage := sequence_execute (program arguments)
    (sequence (NLAFastPolynomialDivisionMachine.divisionProgram (NLAToomRootProgram.rootProgram k))
      (sequence restoreProgram (program (finishAssignments k)))) 6 (td+1+(2+1+17))
    {saved with pc := 0} ready (relocateState (NLAFastPolynomialDivisionMachine.divisionProgram (NLAToomRootProgram.rootProgram k)).length
      (relocateState restoreProgram.length result)) ea sa divisionStage.1 divisionStage.2
  have whole := sequence_execute saveProgram
    (sequence (program arguments) (sequence (NLAFastPolynomialDivisionMachine.divisionProgram (NLAToomRootProgram.rootProgram k))
      (sequence restoreProgram (program (finishAssignments k))))) 2 (6+1+(td+1+(2+1+17)))
    initial saved (relocateState (program arguments).length
      (relocateState (NLAFastPolynomialDivisionMachine.divisionProgram (NLAToomRootProgram.rootProgram k)).length
        (relocateState restoreProgram.length result))) es ss argumentStage.1 argumentStage.2
  refine ⟨2+1+(6+1+(td+1+(2+1+17))),_,whole.1,whole.2,?_,?_,capF,?_,nF,?_,mp,lp,posP,upperP,?_,?_,?_,?_,?_,?_,by dsimp [M,L,K,P] at *;omega⟩
  · simp [relocateState,result,run_pc,program_length,arguments,saveProgram,restoreProgram,
      NLAFastPolynomialDivisionMachine.divisionProgram_length,finishAssignments]
    omega
  · change result.indices 1524 = frontier+4*M+2*N+2*P
    dsimp [wb,B] at qF
    simpa [Nat.add_assoc] using qF
  · change result.indices 1526 = frontier+4*M
    dsimp [B] at rF
    simpa [Nat.add_assoc] using rF
  · change result.indices 1601 = frontier+4*M+2*N+(10+67*k)*P
    dsimp [B] at endF
    simpa [Nat.add_assoc] using endF
  · intro i hi
    change readComplex result.memory _ i = _
    have address : arena+(frontier+4*M+2*N+2*P) = wb+2*P := by dsimp [wb,B];omega
    rw [address]
    have address' : B+2*M+2*M+2*N+2*P = wb+2*P := by dsimp [wb];omega
    have hq := coeffQ i hi
    rw [address'] at hq
    simpa [result,restored,restoreResult,run_memory] using hq
  · intro i hi
    change readComplex result.memory _ i = _
    have address : arena+(frontier+4*M) = B+2*M+2*M := by dsimp [B];omega
    rw [address]
    simpa [result,restored,restoreResult,run_memory,M] using coeffR i hi
  · apply Complex.ext
    · change result.registers 32 = initial.registers 32
      simpa [result,restored,restoreResult,run_reals,ready,saved,saveResult] using regD 40 (by decide)
    · change result.registers 33 = initial.registers 33
      simpa [result,restored,restoreResult,run_reals,ready,saved,saveResult] using regD 41 (by decide)
  · intro x hx
    change result.memory x = initial.memory x
    change x < arena+frontier ∨ arena+(frontier+4*M+2*N+(10+67*k)*P) ≤ x at hx
    have hx' : x < B ∨ wb+10*P+NLAToomRootExecution.scratchWords k P ≤ x := by
      simpa [B,wb,NLAToomRootExecution.scratchWords,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,
        Nat.add_mul,Nat.mul_add] using hx
    have hWb : B+2*M+2*M+2*N = wb := by dsimp [wb];omega
    rw [←hWb] at hx'
    simpa [result,restored,restoreResult,run_memory,ready,saved,saveResult] using memD x hx'
  · intro i hi h24 h25 h26 h27 h40 h42 h43 h44 h45 h01
    change result.indices i = initial.indices i
    rw [finishAssignments_frame k _ i h24 h25 h26 h27 h42 h43 h44 h45 h01]
    exact frameV i hi h40
  · intro i hi h40 h41
    change result.registers i = initial.registers i
    rw [run_reals]
    rw [restoreResult_frame _ i (by omega) (by omega)]
    exact (regD i hi).trans (by simpa [ready,run_reals,saved] using saveResult_frame initial i h40 h41)

theorem euclideanProgram_in_caller (before after : Program) (stop : Instruction) (k N arena cRel dRel frontier : ℕ) (hk : 2 ≤ k)
    (C D : Polynomial ℂ) (hD : D ≠ 0) (hDegreeC : C.degree < (N : WithBot ℕ))
    (hBeforeC : cRel+2*N ≤ frontier)
    (hBeforeD : dRel+2*(D.natDegree+1) ≤ frontier)
    (initial : MachineState) (hpc : initial.pc = before.length)
    (hCountC : initial.indices 1513 = N) (hCountD : initial.indices 1514 = D.natDegree+1)
    (hArena : initial.indices 1600 = arena) (hCRel : initial.indices 1517 = cRel)
    (hDRel : initial.indices 1518 = dRel) (hFrontier : initial.indices 1601 = frontier)
    (hCWords : ∀ i < N, readComplex initial.memory (arena+cRel) i = C.coeff i)
    (hDWords : ∀ i < D.natDegree+1, readComplex initial.memory (arena+dRel) i = D.coeff i) :
    let M := D.natDegree+1
    let L := N-D.natDegree
    let P := NLATruncatedReciprocalMachine.workCapacity M L
    let K := Nat.clog 2 (max M L)
    let qRel := frontier+4*M+2*N+2*P
    let rRel := frontier+4*M
    let newFrontier := frontier+4*M+2*N+(10+67*k)*P
    ∃ ticks final, execute (embedProgram before (euclideanProgram k) after stop) ticks initial = some final ∧
      (embedProgram before (euclideanProgram k) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+(814+4*(NLAToomRootProgram.rootProgram k).length) ∧
      final.indices 1524 = qRel ∧ final.indices 1525 = P ∧
      final.indices 1526 = rRel ∧ final.indices 1527 = N ∧ final.indices 1601 = newFrontier ∧
      M ≤ P ∧ L ≤ P ∧ 0 < P ∧ P < 2*max 1 (max M L) ∧
      (∀ i < P, readComplex final.memory (arena+qRel) i = (C/D).coeff i) ∧
      (∀ i < N, readComplex final.memory (arena+rRel) i = (C%D).coeff i) ∧
      word final 32 33 = word initial 32 33 ∧
      (∀ x, x < arena+frontier ∨ arena+newFrontier ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 1500 ≤ i → i ≠ 1524 → i ≠ 1525 → i ≠ 1526 → i ≠ 1527 → i ≠ 1540 →
        i ≠ 1542 → i ≠ 1543 → i ≠ 1544 → i ≠ 1545 → i ≠ 1601 → final.indices i = initial.indices i) ∧
      (∀ i, 34 ≤ i → i ≠ 40 → i ≠ 41 → final.registers i = initial.registers i) ∧
      ticks ≤ K*(2*NLAToomRootExecution.rootClock k P+48*P+102)+2*NLAToomRootExecution.rootClock k P+
        113*P+52*N+11*L+72*M+3*K+479 := by
  dsimp only
  have h := euclideanProgram_correct k N arena cRel dRel frontier hk C D hD hDegreeC hBeforeC hBeforeD
    {initial with pc := 0} rfl hCountC hCountD hArena hCRel hDRel hFrontier hCWords hDWords
  dsimp only at h
  obtain ⟨ticks,final,hRun,hHalt,hPc,hRest⟩ := h
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before (euclideanProgram k) after stop ticks {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨ticks,relocateState before.length final,hAll,
    embedProgram_halt_target before (euclideanProgram k) after stop final hHalt,
    congrArg (before.length+·) hPc,hRest⟩

theorem output_ranges (k N M P frontier : ℕ) :
    frontier ≤ frontier+4*M+2*N+(10+67*k)*P ∧
    (frontier+4*M+2*N+2*P)+2*P ≤ frontier+4*M+2*N+(10+67*k)*P ∧
    (frontier+4*M)+2*N ≤ frontier+4*M+2*N+(10+67*k)*P := by
  have h := Nat.mul_le_mul_right P (by omega : 4 ≤ 10+67*k)
  omega

theorem euclidean_support (N : ℕ) (C D : Polynomial ℂ) (hD : D ≠ 0)
    (hDegreeC : C.degree < (N : WithBot ℕ)) :
    (C/D).degree < ((N-D.natDegree : ℕ) : WithBot ℕ) ∧
    (C%D).degree < (D.natDegree : WithBot ℕ) := by
  let g := NLAComplexPolynomialScale.scaledPolynomial D D.leadingCoeff
  have hgn : g.natDegree = D.natDegree := natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hD))
  have hSupport := NLANewtonQuotientMachine.quotient_support_all N C g
    (NLAComplexPolynomialScale.scaledPolynomial_monic D hD) hDegreeC
  have hQuotient : C/D = NLAComplexPolynomialScale.scaledPolynomial (C /ₘ g) D.leadingCoeff := by
    simpa only [g,NLAComplexPolynomialScale.scaledPolynomial,mul_comm D (Polynomial.C D.leadingCoeff⁻¹)] using
      (Polynomial.div_def (p := C) (q := D))
  constructor
  · rw [hQuotient]
    apply NLAComplexPolynomialScale.scaledPolynomial_degree
    simpa only [hgn] using hSupport
  · simpa only [degree_eq_natDegree hD] using degree_mod_lt C hD

end NLAPolynomialEuclideanDivision
end

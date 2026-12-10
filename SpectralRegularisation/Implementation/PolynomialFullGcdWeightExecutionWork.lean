module

public import SpectralRegularisation.Implementation.PolynomialFullGcdWeightProgramWork

@[expose] public section

/-! Whole charged update of the outer prefix weight. Counts and leading
coefficients are ordinary metadata/register inputs; the scalar powers and
complex divisions are executed by the earlier Euclidean weight routine. -/
noncomputable section
set_option maxRecDepth 32768
namespace NLAPolynomialFullGcdWeightExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialFirstReturn (sequence sequence_execute)
open NLAPolynomialFullGcdWeightProgram
open NLAResultantScalarFactorMachine (word)
attribute [local irreducible] run

theorem input_values (s : MachineState) (n m : ℕ)
    (hN : s.indices 13000=n+1) (hM : s.indices 13001=m+1) :
    let v:=run inputAssignments s
    v.indices 13010=0 ∧ v.indices 1130=n ∧ v.indices 1131=m ∧ v.indices 1621=0 ∧
    v.indices 13020=s.indices 0 ∧ v.indices 13021=s.indices 1 ∧
    v.indices 13022=s.indices 15 ∧ v.indices 13023=s.indices 16 ∧
    v.indices 13024=s.indices 17 ∧ v.indices 13025=s.indices 18 ∧
    v.indices 13026=s.indices 19 ∧ v.indices 13027=s.indices 20 ∧ v.indices 13028=s.indices 21 := by
  simp [inputAssignments,run,applyAssignment,value,destination,hN,hM]

theorem input_frame (s : MachineState) (i : ℕ) (hi : 13040 ≤ i) :
    (run inputAssignments s).indices i=s.indices i := by
  apply run_index_outside
  simp [inputAssignments,destination]
  omega

theorem output_values (s : MachineState) (hz : s.indices 13010=0) :
    let v:=run outputAssignments s
    v.indices 0=s.indices 13020 ∧ v.indices 1=s.indices 13021 ∧
    v.indices 15=s.indices 13022 ∧ v.indices 16=s.indices 13023 ∧
    v.indices 17=s.indices 13024 ∧ v.indices 18=s.indices 13025 ∧
    v.indices 19=s.indices 13026 ∧ v.indices 20=s.indices 13027 ∧ v.indices 21=s.indices 13028 := by
  simp [outputAssignments,run,applyAssignment,value,destination,hz]

theorem output_frame (s : MachineState) (i : ℕ) (hi : 22 ≤ i) :
    (run outputAssignments s).indices i=s.indices i := by
  apply run_index_outside
  simp [outputAssignments,destination]
  omega

theorem weightProgram_correct (n m : ℕ) (initial : MachineState) (hpc : initial.pc=0)
    (hN : initial.indices 13000=n+1) (hM : initial.indices 13001=m+1)
    (hLeading : word initial 34 35 ≠ 0) :
    ∃ ticks final,execute weightProgram ticks initial=some final ∧ Halted weightProgram final ∧
      word final 64 65=word initial 64 65*
        (word initial 48 49*((-1)^(n*m)*word initial 38 39^n/word initial 34 35^m)) ∧
      final.indices 0=initial.indices 0 ∧ final.indices 1=initial.indices 1 ∧
      final.indices 15=initial.indices 15 ∧ final.indices 16=initial.indices 16 ∧
      final.indices 17=initial.indices 17 ∧ final.indices 18=initial.indices 18 ∧
      final.indices 19=initial.indices 19 ∧ final.indices 20=initial.indices 20 ∧
      final.indices 21=initial.indices 21 ∧ final.memory=initial.memory ∧
      (∀ i,13040 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=initial.registers i) ∧
      ticks ≤ 22*(Nat.clog 2 (n+1)+Nat.clog 2 (m+1)+Nat.clog 2 (n*m+1))+121 := by
  let ready:=run inputAssignments initial
  obtain ⟨zeroR,nR,mR,parR,nC,mC,cC,dC,endC,qC,nqC,matC,tC⟩:=input_values initial n m hN hM
  let scalars:=realSetupResult {ready with pc:=0}
  obtain ⟨localR,alphaR,betaR⟩:=realSetup_values {ready with pc:=0}
  have realR : ready.registers=initial.registers:=run_reals _ _
  have ls : word scalars 32 33=word initial 48 49 :=
    localR.trans (by simp only [word,realR])
  have als : word scalars 36 37=word initial 34 35 :=
    alphaR.trans (by simp only [word,realR])
  have bs : word scalars 38 39=word initial 38 39 :=
    betaR.trans (by simp only [word,realR])
  have alphaS : word scalars 36 37 ≠ 0 := by rw [als];exact hLeading
  obtain ⟨tw,v,ew,hw,pcW,weightW,parW,bparW,signW,memW,ixW,regW,costW⟩:=
    NLAPolynomialEuclideanWeight.weightProgram_correct n m 0 (by decide) {scalars with pc:=0}
      rfl nR mR parR alphaS
  have cache (i : ℕ) (hi : 13000 ≤ i) : v.indices i=ready.indices i :=
    ixW i (by omega) (by omega) (by omega)
  let product:=globalProductResult {v with pc:=0}
  obtain ⟨ep,hp⟩:=globalProductProgram_correct {v with pc:=0} rfl
  let result:=run outputAssignments {product with pc:=0}
  have zeroP : product.indices 13010=0:=(cache _ (by decide)).trans zeroR
  obtain ⟨nO,mO,cO,dO,endO,qO,nqO,matO,tO⟩:=output_values {product with pc:=0} zeroP
  obtain ⟨eo,ho,_⟩:=program_correct outputAssignments {product with pc:=0} rfl
  have last:=sequence_execute globalProductProgram (program outputAssignments)
    7 9 {v with pc:=0} product result ep hp eo ho
  have weighted:=sequence_execute NLAPolynomialEuclideanWeight.weightProgram
    (sequence globalProductProgram (program outputAssignments)) tw (7+1+9)
    {scalars with pc:=0} v (relocateState globalProductProgram.length result) ew hw last.1 last.2
  obtain ⟨er,hr⟩:=realSetupProgram_correct {ready with pc:=0} rfl
  have scalarTrace:=sequence_execute realSetupProgram
    (sequence NLAPolynomialEuclideanWeight.weightProgram (sequence globalProductProgram (program outputAssignments)))
    4 (tw+1+(7+1+9)) {ready with pc:=0} scalars
    (relocateState NLAPolynomialEuclideanWeight.weightProgram.length
      (relocateState globalProductProgram.length result)) er hr weighted.1 weighted.2
  obtain ⟨en,hn,_⟩:=program_correct inputAssignments initial hpc
  have all:=sequence_execute (program inputAssignments)
    (sequence realSetupProgram (sequence NLAPolynomialEuclideanWeight.weightProgram
      (sequence globalProductProgram (program outputAssignments))))
    14 (4+1+(tw+1+(7+1+9))) initial ready
    (relocateState realSetupProgram.length (relocateState NLAPolynomialEuclideanWeight.weightProgram.length
      (relocateState globalProductProgram.length result))) en hn scalarTrace.1 scalarTrace.2
  have keepReal (i : ℕ) (hi : 38 ≤ i) : v.registers i=initial.registers i :=
    (regW i (by omega) (by omega) (by omega)).trans
      ((realSetup_frame {ready with pc:=0} i hi).trans (congrFun realR i))
  have gv : word v 64 65=word initial 64 65 := by
    apply Complex.ext
    · exact keepReal 64 (by decide)
    · exact keepReal 65 (by decide)
  refine ⟨14+1+(4+1+(tw+1+(7+1+9))),_,all.1,all.2,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by omega⟩
  · change word result 64 65= _
    have pr:=globalProduct_value {v with pc:=0}
    have localValue : word v 32 33=word initial 48 49*
        ((-1)^(n*m)*word initial 38 39^n/word initial 34 35^m) := by
      change word v 32 33=word scalars 32 33*((-1)^(n*m)*word scalars 38 39^n/word scalars 36 37^m) at weightW
      simpa only [ls,als,bs] using weightW
    have outReal : result.registers=product.registers:=run_reals _ _
    change word product 64 65=word v 64 65*word v 32 33 at pr
    calc word result 64 65=word product 64 65 := by simp only [word,outReal]
      _ = _ := by rw [pr,gv,localValue]
  · exact nO.trans ((cache _ (by decide)).trans nC)
  · exact mO.trans ((cache _ (by decide)).trans mC)
  · exact cO.trans ((cache _ (by decide)).trans cC)
  · exact dO.trans ((cache _ (by decide)).trans dC)
  · exact endO.trans ((cache _ (by decide)).trans endC)
  · exact qO.trans ((cache _ (by decide)).trans qC)
  · exact nqO.trans ((cache _ (by decide)).trans nqC)
  · exact matO.trans ((cache _ (by decide)).trans matC)
  · exact tO.trans ((cache _ (by decide)).trans tC)
  · change result.memory=initial.memory
    exact (run_memory _ _).trans (memW.trans (run_memory _ _))
  · intro i hi
    exact (output_frame {product with pc:=0} i (by omega)).trans
      ((cache i (by omega)).trans (input_frame initial i hi))
  · intro i hi
    change result.registers i=initial.registers i
    rw [show result.registers=product.registers from run_reals _ _]
    exact (globalProduct_frame {v with pc:=0} i hi).trans (keepReal i (by omega))

end NLAPolynomialFullGcdWeightExecution
end

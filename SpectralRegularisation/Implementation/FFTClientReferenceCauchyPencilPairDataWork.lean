module

/- Attributed higher-client port of ReferenceCauchyPencilPairDataWork; original guarded
source SHA256 02f673ee93d5bcab565e60feb8186d7181455959926382b4de95f004a922d0aa. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilPairCallsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilPairData
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientReferenceCauchyPencilPairProgram NLAFFTClientReferenceCauchyPencilPairCalls

structure InputCache (n k lambda K L R x y A : ℕ) (s : MachineState) : Prop where
 n_eq : s.indices 50200=n
 k_eq : s.indices 50201=k
 lambda_eq : s.indices 50202=lambda
 K_eq : s.indices 50203=K
 L_eq : s.indices 50204=L
 R_eq : s.indices 50205=R
 x_eq : s.indices 50206=x
 y_eq : s.indices 50207=y
 A_eq : s.indices 50208=A
 zero_eq : s.indices 50290=0
 one_eq : s.indices 50291=1
 two_eq : s.indices 50292=2

structure Cached (n k lambda K L R x y A : ℕ) (s : MachineState) : Prop extends InputCache n k lambda K L R x y A s where
 B_eq : s.indices 50210=coefficientBase n k A
 count_eq : s.indices 50211=n+1
 words_eq : s.indices 50212=2*(n+1)
 p1_eq : s.indices 50213=p1Base n (coefficientBase n k A)
 q_eq : s.indices 50214=qBase n (coefficientBase n k A)
 scratch_eq : s.indices 50215=scratch n (coefficientBase n k A)
 augK_eq : s.indices 50216=NLAReferenceCauchyPencilAugmentationData.kBase k A
 augL_eq : s.indices 50217=NLAReferenceCauchyPencilAugmentationData.lBase k A
 augR_eq : s.indices 50218=NLAReferenceCauchyPencilAugmentationData.rBase n k A
 order_eq : s.indices 50219=k+1

theorem setup_cached (radix n k lambda K L R x y A : ℕ) (s : MachineState)
    (hn : s.indices 50100=n) (hk : s.indices 50101=k) (hlambda : s.indices 50102=lambda)
    (hK : s.indices 50103=K) (hL : s.indices 50104=L) (hR : s.indices 50105=R)
    (hx : s.indices 50106=x) (hy : s.indices 50107=y) (hA : s.indices 50108=A) :
    InputCache n k lambda K L R x y A (prepared radix 0 1 setupAssignments s) := by
  constructor <;>
    simp [prepared_index,setupAssignments,run,applyAssignment,value,destination,
      hn,hk,hlambda,hK,hL,hR,hx,hy,hA]

theorem setup_arguments (radix n k lambda K L R x y A : ℕ) (s : MachineState)
    (hn : s.indices 50100=n) (hk : s.indices 50101=k) (hlambda : s.indices 50102=lambda)
    (hK : s.indices 50103=K) (hL : s.indices 50104=L) (hR : s.indices 50105=R)
    (hx : s.indices 50106=x) (hy : s.indices 50107=y) (hA : s.indices 50108=A) :
    let t:=prepared radix 0 1 setupAssignments s
    t.indices 49900=n ∧ t.indices 49901=k ∧ t.indices 49902=K ∧ t.indices 49903=L ∧
      t.indices 49904=R ∧ t.indices 49905=x ∧ t.indices 49906=y ∧ t.indices 49907=A := by
  dsimp only
  simp [prepared_index,setupAssignments,run,applyAssignment,value,destination,
    hn,hk,hlambda,hK,hL,hR,hx,hy,hA]

theorem input_transfer (n k lambda K L R x y A threshold : ℕ) (s t : MachineState)
    (h : InputCache n k lambda K L R x y A s) (hb : threshold ≤ 50200)
    (hi : ∀i,threshold ≤ i → t.indices i=s.indices i) : InputCache n k lambda K L R x y A t := by
  rcases h with ⟨hn,hk,hl,hK,hL,hR,hx,hy,hA,hz,ho,ht⟩
  exact ⟨(hi _ (by omega)).trans hn,(hi _ (by omega)).trans hk,(hi _ (by omega)).trans hl,
    (hi _ (by omega)).trans hK,(hi _ (by omega)).trans hL,(hi _ (by omega)).trans hR,
    (hi _ (by omega)).trans hx,(hi _ (by omega)).trans hy,(hi _ (by omega)).trans hA,
    (hi _ (by omega)).trans hz,(hi _ (by omega)).trans ho,(hi _ (by omega)).trans ht⟩

theorem cached_transfer (n k lambda K L R x y A threshold : ℕ) (s t : MachineState)
    (h : Cached n k lambda K L R x y A s) (hb : threshold ≤ 50200)
    (hi : ∀i,threshold ≤ i → t.indices i=s.indices i) : Cached n k lambda K L R x y A t := by
  exact ⟨input_transfer n k lambda K L R x y A threshold s t h.toInputCache hb hi,
    (hi _ (by omega)).trans h.B_eq,(hi _ (by omega)).trans h.count_eq,
    (hi _ (by omega)).trans h.words_eq,(hi _ (by omega)).trans h.p1_eq,
    (hi _ (by omega)).trans h.q_eq,(hi _ (by omega)).trans h.scratch_eq,
    (hi _ (by omega)).trans h.augK_eq,(hi _ (by omega)).trans h.augL_eq,
    (hi _ (by omega)).trans h.augR_eq,(hi _ (by omega)).trans h.order_eq⟩

theorem first_cached (radix n k lambda K L R x y A : ℕ) (s : MachineState)
    (h : InputCache n k lambda K L R x y A s)
    (h15 : s.indices 15=NLAReferenceCauchyPencilAugmentationData.kBase k A)
    (h16 : s.indices 16=NLAReferenceCauchyPencilAugmentationData.lBase k A)
    (h17 : s.indices 17=NLAReferenceCauchyPencilAugmentationData.rBase n k A)
    (h18 : s.indices 18=coefficientBase n k A) :
    Cached n k lambda K L R x y A (prepared radix 2 3 firstAssignments s) := by
  constructor
  · constructor <;>
      simp [prepared_index,firstAssignments,run,applyAssignment,value,destination,
        h.n_eq,h.k_eq,h.lambda_eq,h.K_eq,h.L_eq,h.R_eq,h.x_eq,h.y_eq,h.A_eq,h.zero_eq,h.one_eq,h.two_eq]
  all_goals simp [prepared_index,firstAssignments,run,applyAssignment,value,destination,
    h.n_eq,h.k_eq,h.zero_eq,h.one_eq,h.two_eq,h15,h16,h17,h18,p1Base,qBase,scratch,Nat.mul_comm]
  all_goals omega

theorem first_arguments (radix n k lambda K L R x y A : ℕ) (s : MachineState)
    (h : InputCache n k lambda K L R x y A s) (h18 : s.indices 18=coefficientBase n k A) :
    let t:=prepared radix 2 3 firstAssignments s
    t.indices 47600=n ∧ t.indices 47601=k ∧ t.indices 47602=lambda ∧ t.indices 47603=K ∧
      t.indices 47604=L ∧ t.indices 47605=R ∧ t.indices 47606=scratch n (coefficientBase n k A) := by
  dsimp only
  simp [prepared_index,firstAssignments,run,applyAssignment,value,destination,
    h.n_eq,h.k_eq,h.lambda_eq,h.K_eq,h.L_eq,h.R_eq,h.zero_eq,h.one_eq,h.two_eq,h18,scratch,Nat.mul_comm]
  omega

theorem cached_prepared (radix b next n k lambda K L R x y A : ℕ) (s : MachineState)
    (h : Cached n k lambda K L R x y A s) (xs : List Assignment)
    (hx : xs=copyPAssignments ∨ xs=secondAssignments ∨ xs=copyP1Assignments ∨
      xs=differenceAssignments ∨ xs=returnAssignments) :
    Cached n k lambda K L R x y A (prepared radix b next xs s) := by
  apply cached_transfer n k lambda K L R x y A 50200 s _ h (by decide)
  intro i hi
  apply prepared_high
  intro z hz
  have hd : ∀z ∈ xs,destination z < 50200 := by
    rcases hx with rfl|rfl|rfl|rfl|rfl <;>
      simp [copyPAssignments,secondAssignments,copyP1Assignments,differenceAssignments,returnAssignments,destination]
  have hzd:=hd z hz
  omega

theorem cached_callResult (radix b next n k lambda K L R x y A : ℕ) (s : MachineState)
    (h : Cached n k lambda K L R x y A s) : Cached n k lambda K L R x y A (callResult radix b next s) :=
  cached_transfer n k lambda K L R x y A 50200 s _ h (by decide) (fun _ _=>rfl)

theorem setting_high (radix b next : ℕ) (xs : List Assignment) (s : MachineState)
    (hx : xs=setupAssignments ∨ xs=firstAssignments ∨ xs=copyPAssignments ∨
      xs=secondAssignments ∨ xs=copyP1Assignments ∨ xs=differenceAssignments ∨ xs=returnAssignments)
    (i : ℕ) (hi : 50300 ≤ i) :
    (prepared radix b next xs s).indices i=s.indices i := by
  apply prepared_high
  intro z hz
  have hd : ∀z ∈ xs,destination z < 50300 := by
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [setupAssignments,firstAssignments,copyPAssignments,secondAssignments,
        copyP1Assignments,differenceAssignments,returnAssignments,destination]
  have hzd:=hd z hz
  omega

theorem copyP_arguments (radix n k lambda K L R x y A : ℕ) (s : MachineState)
    (h : Cached n k lambda K L R x y A s) :
    let t:=prepared radix 4 5 copyPAssignments s
    t.indices 0=2*(n+1) ∧ t.indices 15=scratch n (coefficientBase n k A) ∧ t.indices 16=coefficientBase n k A := by
  dsimp only
  simp [prepared_index,copyPAssignments,run,applyAssignment,value,destination,h.zero_eq,h.words_eq,h.scratch_eq,h.B_eq]

theorem second_arguments (radix n k lambda K L R x y A : ℕ) (s : MachineState)
    (h : Cached n k lambda K L R x y A s) :
    let t:=prepared radix 6 7 secondAssignments s
    t.indices 47600=n ∧ t.indices 47601=k+1 ∧ t.indices 47602=lambda ∧
      t.indices 47603=NLAReferenceCauchyPencilAugmentationData.kBase k A ∧
      t.indices 47604=NLAReferenceCauchyPencilAugmentationData.lBase k A ∧
      t.indices 47605=NLAReferenceCauchyPencilAugmentationData.rBase n k A ∧
      t.indices 47606=scratch n (coefficientBase n k A) := by
  dsimp only
  simp [prepared_index,secondAssignments,run,applyAssignment,value,destination,
    h.zero_eq,h.n_eq,h.order_eq,h.lambda_eq,h.augK_eq,h.augL_eq,h.augR_eq,h.scratch_eq]

theorem copyP1_arguments (radix n k lambda K L R x y A : ℕ) (s : MachineState)
    (h : Cached n k lambda K L R x y A s) :
    let t:=prepared radix 8 9 copyP1Assignments s
    t.indices 0=2*(n+1) ∧ t.indices 15=scratch n (coefficientBase n k A) ∧
      t.indices 16=p1Base n (coefficientBase n k A) := by
  dsimp only
  simp [prepared_index,copyP1Assignments,run,applyAssignment,value,destination,
    h.zero_eq,h.words_eq,h.scratch_eq,h.p1_eq]

theorem difference_arguments (radix n k lambda K L R x y A : ℕ) (s : MachineState)
    (h : Cached n k lambda K L R x y A s) :
    let t:=prepared radix 10 11 differenceAssignments s
    t.indices 0=2*(n+1) ∧ t.indices 15=coefficientBase n k A ∧
      t.indices 16=p1Base n (coefficientBase n k A) ∧ t.indices 17=qBase n (coefficientBase n k A) := by
  dsimp only
  simp [prepared_index,differenceAssignments,run,applyAssignment,value,destination,
    h.zero_eq,h.words_eq,h.B_eq,h.p1_eq,h.q_eq]

theorem return_arguments (radix n k lambda K L R x y A : ℕ) (s : MachineState)
    (h : Cached n k lambda K L R x y A s) :
    let t:=prepared radix 12 13 returnAssignments s
    t.indices 0=n+1 ∧ t.indices 1=k ∧ t.indices 15=coefficientBase n k A ∧
      t.indices 16=p1Base n (coefficientBase n k A) ∧ t.indices 17=qBase n (coefficientBase n k A) ∧
      t.indices 18=scratch n (coefficientBase n k A) := by
  dsimp only
  simp [prepared_index,returnAssignments,run,applyAssignment,value,destination,
    h.zero_eq,h.count_eq,h.k_eq,h.B_eq,h.p1_eq,h.q_eq,h.scratch_eq]

end NLAFFTClientReferenceCauchyPencilPairData

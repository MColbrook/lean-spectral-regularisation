module

public import SpectralRegularisation.Implementation.ReferenceCauchyPencilAugmentationCallsWork
public import SpectralRegularisation.Implementation.OrdinaryComplexConcatenateRootWork
public import SpectralRegularisation.Implementation.ComplexUnitLastRowRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAReferenceCauchyPencilAugmentationData
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAReferenceCauchyPencilAugmentationProgram NLAReferenceCauchyPencilAugmentationCalls

def kBase (k B : ℕ) : ℕ := B+2*k
def kBottom (k B : ℕ) : ℕ := kBase k B+2*(k*(k+1))
def lBase (k B : ℕ) : ℕ := kBottom k B+2*(k+1)
def rBase (n k B : ℕ) : ℕ := lBase k B+2*((k+1)*n)
def endAddress (n k B : ℕ) : ℕ := rBase n k B+2*((k+1)*n)

structure Cached (n k K L R x y B : ℕ) (s : MachineState) : Prop where
 n_eq : s.indices 49920=n
 k_eq : s.indices 49921=k
 K_eq : s.indices 49922=K
 L_eq : s.indices 49923=L
 R_eq : s.indices 49924=R
 x_eq : s.indices 49925=x
 y_eq : s.indices 49926=y
 base_eq : s.indices 49927=B
 order_eq : s.indices 49928=k+1
 zeroWords_eq : s.indices 49929=2*k
 kBase_eq : s.indices 49930=kBase k B
 kRows_eq : s.indices 49932=k*(k+1)
 kWords_eq : s.indices 49931=2*(k*(k+1))
 kBottom_eq : s.indices 49933=kBottom k B
 orderWords_eq : s.indices 49934=2*(k+1)
 lBase_eq : s.indices 49935=lBase k B
 kn_eq : s.indices 49936=k*n
 pn_eq : s.indices 49937=(k+1)*n
 pnWords_eq : s.indices 49938=2*((k+1)*n)
 rBase_eq : s.indices 49939=rBase n k B
 end_eq : s.indices 49940=endAddress n k B
 zero_eq : s.indices 49947=0
 one_eq : s.indices 49948=1
 two_eq : s.indices 49949=2

theorem setup_cached (radix n k K L R x y B : ℕ) (s : MachineState)
    (hn : s.indices 49900=n) (hk : s.indices 49901=k)
    (hK : s.indices 49902=K) (hL : s.indices 49903=L)
    (hR : s.indices 49904=R) (hx : s.indices 49905=x)
    (hy : s.indices 49906=y) (hB : s.indices 49907=B) :
    Cached n k K L R x y B (prepared radix 0 1 setupAssignments s) := by
  constructor <;>
    simp [prepared_index,setupAssignments,run,applyAssignment,value,destination,
      hn,hk,hK,hL,hR,hx,hy,hB,kBase,kBottom,lBase,rBase,endAddress,Nat.mul_comm]

theorem setup_arguments (radix n k K L R x y B : ℕ) (s : MachineState)
    (hn : s.indices 49900=n) (hk : s.indices 49901=k)
    (hK : s.indices 49902=K) (hL : s.indices 49903=L)
    (hR : s.indices 49904=R) (hx : s.indices 49905=x)
    (hy : s.indices 49906=y) (hB : s.indices 49907=B) :
    let t:=prepared radix 0 1 setupAssignments s
    t.indices 0=2*k ∧ t.indices 16=B := by
  dsimp only
  simp [prepared_index,setupAssignments,run,applyAssignment,value,destination,
    hn,hk,hK,hL,hR,hx,hy,hB,Nat.mul_comm]

theorem cached_transfer (n k K L R x y B threshold : ℕ) (s t : MachineState)
    (h : Cached n k K L R x y B s) (hb : threshold≤49920)
    (hi : ∀i,threshold≤ i → t.indices i=s.indices i) :
    Cached n k K L R x y B t := by
  rcases h with ⟨hn,hk,hK,hL,hR,hx,hy,hB,hp,hzw,hkb,hkr,hkw,hkbot,hop,hlb,hkn,hpn,hpnw,hrb,he,hz,ho,ht⟩
  exact ⟨(hi _ (by omega)).trans hn,(hi _ (by omega)).trans hk,
    (hi _ (by omega)).trans hK,(hi _ (by omega)).trans hL,
    (hi _ (by omega)).trans hR,(hi _ (by omega)).trans hx,
    (hi _ (by omega)).trans hy,(hi _ (by omega)).trans hB,
    (hi _ (by omega)).trans hp,(hi _ (by omega)).trans hzw,
    (hi _ (by omega)).trans hkb,(hi _ (by omega)).trans hkr,
    (hi _ (by omega)).trans hkw,(hi _ (by omega)).trans hkbot,
    (hi _ (by omega)).trans hop,(hi _ (by omega)).trans hlb,
    (hi _ (by omega)).trans hkn,(hi _ (by omega)).trans hpn,
    (hi _ (by omega)).trans hpnw,(hi _ (by omega)).trans hrb,
    (hi _ (by omega)).trans he,(hi _ (by omega)).trans hz,
    (hi _ (by omega)).trans ho,(hi _ (by omega)).trans ht⟩

theorem cached_prepared (radix b next n k K L R x y B : ℕ) (s : MachineState)
    (h : Cached n k K L R x y B s) (xs : List Assignment)
    (hx : xs=kTopAssignments ∨ xs=kBottomAssignments ∨ xs=leftAssignments ∨
      xs=rightAssignments ∨ xs=returnAssignments) :
    Cached n k K L R x y B (prepared radix b next xs s) := by
  apply cached_transfer n k K L R x y B 49920 s _ h (by decide)
  intro i hi
  apply prepared_high
  intro z hz
  have hd : ∀z∈xs,destination z<49920 := by
    rcases hx with rfl|rfl|rfl|rfl|rfl <;>
      simp [kTopAssignments,kBottomAssignments,leftAssignments,rightAssignments,
        returnAssignments,destination]
  have hzd:=hd z hz
  omega

theorem callResult_memory (radix b next : ℕ) (s : MachineState) :
    (callResult radix b next s).memory=s.memory := rfl
theorem callResult_indices (radix b next : ℕ) (s : MachineState) :
    (callResult radix b next s).indices=s.indices := rfl
theorem callResult_reals (radix b next : ℕ) (s : MachineState) :
    (callResult radix b next s).registers=s.registers := rfl
theorem callResult_pc (radix b next : ℕ) (s : MachineState) :
    (callResult radix b next s).pc=address radix next := rfl
theorem prepared_pc (radix b next : ℕ) (xs : List Assignment) (s : MachineState) :
    (prepared radix b next xs s).pc=address radix next := rfl

theorem cached_callResult (radix b next n k K L R x y B : ℕ) (s : MachineState)
    (h : Cached n k K L R x y B s) :
    Cached n k K L R x y B (callResult radix b next s) := by
  exact cached_transfer n k K L R x y B 49920 s _ h (by decide) (fun _ _=>rfl)

theorem setting_high (radix b next : ℕ) (xs : List Assignment) (s : MachineState)
    (hx : xs=setupAssignments ∨ xs=kTopAssignments ∨ xs=kBottomAssignments ∨
      xs=leftAssignments ∨ xs=rightAssignments ∨ xs=returnAssignments)
    (i : ℕ) (hi : 49950≤ i) :
    (prepared radix b next xs s).indices i=s.indices i := by
  apply prepared_high
  intro z hz
  have hd : ∀z∈xs,destination z<49950 := by
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [setupAssignments,kTopAssignments,kBottomAssignments,leftAssignments,
        rightAssignments,returnAssignments,destination]
  have hzd:=hd z hz
  omega

theorem kTop_arguments (radix n k K L R x y B : ℕ) (s : MachineState)
    (h : Cached n k K L R x y B s) :
    let t:=prepared radix 2 3 kTopAssignments s
    t.indices 49600=k ∧ t.indices 49601=k ∧ t.indices 49602=K ∧
      t.indices 49603=B ∧ t.indices 49604=kBase k B := by
  dsimp only
  simp [prepared_index,kTopAssignments,run,applyAssignment,value,destination,
    h.zero_eq,h.k_eq,h.K_eq,h.base_eq,h.kBase_eq]

theorem kBottom_arguments (radix n k K L R x y B : ℕ) (s : MachineState)
    (h : Cached n k K L R x y B s) :
    let t:=prepared radix 4 5 kBottomAssignments s
    t.indices 49400=k ∧ t.indices 49401=kBottom k B := by
  dsimp only
  simp [prepared_index,kBottomAssignments,run,applyAssignment,value,destination,
    h.zero_eq,h.k_eq,h.kBottom_eq]

theorem left_arguments (radix n k K L R x y B : ℕ) (s : MachineState)
    (h : Cached n k K L R x y B s) :
    let t:=prepared radix 6 7 leftAssignments s
    t.indices 49650=k*n ∧ t.indices 49651=n ∧ t.indices 49652=L ∧
      t.indices 49653=y ∧ t.indices 49654=lBase k B := by
  dsimp only
  simp [prepared_index,leftAssignments,run,applyAssignment,value,destination,
    h.zero_eq,h.kn_eq,h.n_eq,h.L_eq,h.y_eq,h.lBase_eq]

theorem right_arguments (radix n k K L R x y B : ℕ) (s : MachineState)
    (h : Cached n k K L R x y B s) :
    let t:=prepared radix 8 9 rightAssignments s
    t.indices 49600=n ∧ t.indices 49601=k ∧ t.indices 49602=R ∧
      t.indices 49603=x ∧ t.indices 49604=rBase n k B := by
  dsimp only
  simp [prepared_index,rightAssignments,run,applyAssignment,value,destination,
    h.zero_eq,h.n_eq,h.k_eq,h.R_eq,h.x_eq,h.rBase_eq]

theorem return_arguments (radix n k K L R x y B : ℕ) (s : MachineState)
    (h : Cached n k K L R x y B s) :
    let t:=prepared radix 10 11 returnAssignments s
    t.indices 0=n ∧ t.indices 1=k+1 ∧ t.indices 15=kBase k B ∧
      t.indices 16=lBase k B ∧ t.indices 17=rBase n k B ∧
      t.indices 18=endAddress n k B := by
  dsimp only
  simp [prepared_index,returnAssignments,run,applyAssignment,value,destination,
    h.zero_eq,h.n_eq,h.order_eq,h.kBase_eq,h.lBase_eq,h.rBase_eq,h.end_eq]

theorem returned_halted (radix : ℕ) (s : MachineState) :
    Halted (augmentationProgram radix) (prepared radix 10 11 returnAssignments s) :=
  program_halted radix _ (prepared_pc radix 10 11 returnAssignments s)

theorem layout_order (n k B : ℕ) :
    B≤ kBase k B ∧ kBase k B≤ kBottom k B ∧ kBottom k B≤ lBase k B ∧
      lBase k B≤ rBase n k B ∧ rBase n k B≤ endAddress n k B := by
  simp only [kBase,kBottom,lBase,rBase,endAddress]
  omega

theorem layout_end (n k B : ℕ) :
    endAddress n k B=B+2*k+2*(k+1)^2+4*n*(k+1) := by
  unfold endAddress rBase lBase kBottom kBase
  ring

end NLAReferenceCauchyPencilAugmentationData

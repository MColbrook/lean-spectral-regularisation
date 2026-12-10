module

public import SpectralRegularisation.Implementation.QuotientProductBFSShapeWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductDFSLayout
open NLAQuotientProductBFSShape

def leftBase (N arena : ℕ) : ℕ := arena+4*N
def rightBase (N arena : ℕ) : ℕ := arena+12*N
def productsBase (N arena : ℕ) : ℕ := arena+20*N
def fftBase (N arena : ℕ) : ℕ := arena+28*N
def headerAddress (N arena : ℕ) : ℕ := arena+44*N
def childArena (N arena : ℕ) : ℕ := arena+256*N
def subtreeEnd (N arena : ℕ) : ℕ := arena+512*N
def pushStack (S parity : ℕ) : ℕ := 2*S+parity

theorem recover_exponent (h : ℕ) : 2*(nextExponent h-1)-h%2=h := by
  unfold nextExponent
  omega

theorem row_words (h : ℕ) : 2*(transformLength h*coefficientDim h)=8*2^h := by
  rw [transform_volume]
  ring

theorem fft_words (h : ℕ) : 4*(transformLength h*coefficientDim h)=16*2^h := by
  rw [transform_volume]
  ring

theorem arrays_before_fft (h arena : ℕ) :
    leftBase (2^h) arena+2*(transformLength h*coefficientDim h) ≤ rightBase (2^h) arena ∧
    rightBase (2^h) arena+2*(transformLength h*coefficientDim h) ≤ productsBase (2^h) arena ∧
    productsBase (2^h) arena+2*(transformLength h*coefficientDim h) ≤ fftBase (2^h) arena := by
  rw [row_words]
  unfold leftBase rightBase productsBase fftBase
  omega

theorem fft_end (h arena : ℕ) : fftBase (2^h) arena+4*(transformLength h*coefficientDim h)=headerAddress (2^h) arena := by
  rw [fft_words]
  unfold fftBase headerAddress
  omega

theorem header_before_child (N arena : ℕ) (hN : 0<N) : headerAddress N arena+1 ≤ childArena N arena := by
  unfold headerAddress childArena
  omega

theorem source_rows_before_child (h arena q : ℕ) (hq : q<transformLength h) :
    leftBase (2^h) arena+2*(q*coefficientDim h)+2*coefficientDim h ≤ childArena (2^h) arena ∧
    rightBase (2^h) arena+2*(q*coefficientDim h)+2*coefficientDim h ≤ childArena (2^h) arena := by
  have hrow : q+1 ≤ transformLength h := by omega
  have hm:=Nat.mul_le_mul_right (coefficientDim h) hrow
  have hv:=transform_volume h
  unfold leftBase rightBase childArena
  constructor <;> nlinarith only [hm,hv]

theorem product_row_before_child (h arena q : ℕ) (hq : q<transformLength h) :
    productsBase (2^h) arena+2*(q*coefficientDim h)+2*coefficientDim h ≤ childArena (2^h) arena := by
  have hrow : q+1 ≤ transformLength h := by omega
  have hm:=Nat.mul_le_mul_right (coefficientDim h) hrow
  have hv:=transform_volume h
  unfold productsBase childArena
  nlinarith only [hm,hv]

theorem decoder_output_before_source (N arena source : ℕ) (hs : fftBase N arena ≤ source) : arena+4*N ≤ source := by
  unfold fftBase at hs
  omega

theorem child_end_le_subtree (h arena : ℕ) (hh : 6 ≤ h) :
    childArena (2^h) arena+512*coefficientDim h ≤ subtreeEnd (2^h) arena := by
  have hm:=child_frame_space h hh
  unfold childArena subtreeEnd
  omega

theorem parent_arena_recovered (N arena : ℕ) : childArena N arena-256*N=arena := by
  simp only [childArena,Nat.add_sub_cancel_right]

theorem push_pop (S parity : ℕ) (hp : parity<2) :
    pushStack S parity/2=S ∧ pushStack S parity%2=parity := by
  unfold pushStack
  omega

theorem push_positive (S parity : ℕ) (hS : 1 ≤ S) : 2 ≤ pushStack S parity := by
  unfold pushStack
  omega

theorem push_depth_bound (h S : ℕ) (hh : 6 ≤ h) :
    (pushStack S (h%2)+1)*2^(depth (nextExponent h)) ≤ (S+1)*2^(depth h) := by
  have hp : pushStack S (h%2)+1 ≤ 2*(S+1) := by unfold pushStack;omega
  have hm:=Nat.mul_le_mul_right (2^(depth (nextExponent h))) hp
  rw [depth_step h hh,pow_succ]
  nlinarith only [hm]

theorem initial_stack_bound (h : ℕ) : (1+1)*2^(depth h) ≤ 2*(h+1) := by
  exact Nat.mul_le_mul_left 2 (depth_power_le h)

theorem child_frame_lift (h arena : ℕ) (hh : 6 ≤ h) (before after : ℕ→ℝ)
    (hf : ∀x,x<childArena (2^h) arena ∨ childArena (2^h) arena+512*coefficientDim h ≤ x → after x=before x) :
    ∀x,x<arena ∨ subtreeEnd (2^h) arena ≤ x → after x=before x := by
  intro x hx
  apply hf
  have he:=child_end_le_subtree h arena hh
  unfold childArena subtreeEnd at *
  omega

theorem child_preserves_header (h arena : ℕ) (before after : ℕ→ℝ)
    (hf : ∀x,x<childArena (2^h) arena ∨ childArena (2^h) arena+512*coefficientDim h ≤ x → after x=before x) :
    after (headerAddress (2^h) arena)=before (headerAddress (2^h) arena) := by
  apply hf
  left
  have hp : 0<2^h := by positivity
  have hm:=header_before_child (2^h) arena hp
  omega

end NLAQuotientProductDFSLayout

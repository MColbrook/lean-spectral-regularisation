module

public import SpectralRegularisation.Implementation.RootBatchReferenceUniformSelectedRowWork
public import SpectralRegularisation.Implementation.RootBatchMomentExponentBalanceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootBatch.FinalQ
  NLARootBatch.ExactHead NLARootPhaseParameters

def selectedSignedPanelClock (n L m r l F : ℕ) : ℕ :=
  m*(selectedRowPrice n L (finalBits n) l F+2)+m*(selectedRowPrice n L (finalBits n) r F+2)+3400*n*m+16

def selectedPanelPhaseConstant (c : ℕ) : ℕ := 972*(100000000*(c+2))

theorem selected_signed_panel_nat_clock (p : Parameters) (m r l F c : ℕ) (mn : m≤p.n)
    (rn : r≤phaseK p.n+1) (ln : l≤phaseK p.n+1) (front : Nat.clog 2 (F+1)≤c*(p.L+1)) :
    selectedSignedPanelClock p.n p.L m r l F≤
      (100000000*(c+2))*(p.n*m+p.n*(phaseK p.n+2)^2)*(p.L+1)^2 := by
  let n:=p.n
  let L:=p.L
  let W:=phaseK p.n+2
  let Q:=n*m+n*W^2
  let E:=Q*(L+1)^2
  have n1:1≤n:=by have:=p.order;omega
  have w1:1≤W^2:=one_le_pow₀ (by dsimp [W];omega)
  have nW:n≤n*W^2:=Nat.le_mul_of_pos_right n w1
  have q1:1≤Q:=by dsimp [Q];omega
  have e1:1≤E:=one_le_mul_of_one_le_of_one_le q1 (one_le_pow₀ (by omega))
  have nh:n*m≤Q:=by dsimp [Q];omega
  have nw:n*W^2≤Q:=by dsimp [Q];omega
  have mq:m≤Q:=mn.trans (nW.trans nw)
  have hsq:L+1≤(L+1)^2:=by nlinarith only [Nat.zero_le L]
  have low:L≤(L+1)^2:=by omega
  have nmE:n*m*L≤E:=Nat.mul_le_mul nh low
  have mWE:m*W^2*(L+1)≤E:=Nat.mul_le_mul
    ((Nat.mul_le_mul_right (W^2) mn).trans nw) hsq
  have mhE:m*(L+1)^2≤E:=Nat.mul_le_mul_right _ mq
  have nm0:n*m≤E:=nh.trans (Nat.le_mul_of_pos_right Q (by positivity : 0<(L+1)^2))
  have mE:m≤E:=mq.trans (Nat.le_mul_of_pos_right Q (by positivity : 0<(L+1)^2))
  have row(w : ℕ)(width : w≤phaseK p.n+1):
      selectedRowPrice p.n p.L (finalBits p.n) w F≤
        4000000*n*L+40000000*(L+1)*W^2+40000000*(c+1)*(L+1)^2:=by
    have original:=selected_row_price_uniform p w F
    have wb:(w+1)^2≤W^2:=by
      have h:w+1≤W:=by dsimp [W];omega
      exact Nat.pow_le_pow_left h 2
    have jb:Nat.clog 2 (F+1)+L+1≤(c+1)*(L+1):=by dsimp only [L];nlinarith only [front]
    have inside:(w+1)^2+Nat.clog 2 (F+1)+L+1≤W^2+(c+1)*(L+1):=by omega
    have product: (L+10)*((w+1)^2+Nat.clog 2 (F+1)+L+1)≤
        (10*(L+1))*(W^2+(c+1)*(L+1)):=Nat.mul_le_mul (by omega) inside
    calc
      _ ≤4000000*(n*L+10*(L+1)*(W^2+(c+1)*(L+1))):=by
        apply original.trans
        exact Nat.mul_le_mul_left 4000000 (Nat.add_le_add_left product (n*L))
      _ =_:=by ring
  have rm:=Nat.mul_le_mul_left m (row r rn)
  have lm:=Nat.mul_le_mul_left m (row l ln)
  have cm:=Nat.mul_le_mul_left (c+1) mhE
  unfold selectedSignedPanelClock
  have bound:m*(selectedRowPrice p.n p.L (finalBits p.n) l F+2)+
      m*(selectedRowPrice p.n p.L (finalBits p.n) r F+2)+3400*n*m+16≤(100000000*(c+2))*E:=by
    nlinarith only [rm,lm,nmE,mWE,cm,nm0,mE,e1]
  simpa only [E,Q,W,n,L,mul_assoc] using bound

theorem phase_width_square_work (n : ℕ) (n1 : 1≤n) :
    (n:ℝ)*((phaseK n:ℝ)+2)^2≤972*(n:ℝ)^(1+545/576:ℝ) := by
  have width:(phaseK n+2)^2≤4*(phaseK n+1)^5:=by
    calc
      _ ≤(2*(phaseK n+1))^2:=by gcongr;omega
      _ =4*(phaseK n+1)^2:=by ring
      _ ≤_:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have raw:n*(phaseK n+2)^2≤4*(n*(phaseK n+1)^5):=by
    have h:=Nat.mul_le_mul_left n width
    nlinarith only [h]
  have realRaw:(n:ℝ)*((phaseK n:ℝ)+2)^2≤4*((n:ℝ)*((phaseK n:ℝ)+1)^5):=by exact_mod_cast raw
  have bound:=cofactor_phase_power_balance n n1
  linarith only [realRaw,bound]

theorem selected_signed_panel_phase_clock (p : Parameters) (m r l F c : ℕ) (mn : m≤p.n)
    (rn : r≤phaseK p.n+1) (ln : l≤phaseK p.n+1) (front : Nat.clog 2 (F+1)≤c*(p.L+1)) :
    (selectedSignedPanelClock p.n p.L m r l F:ℝ)≤
      (selectedPanelPhaseConstant c:ℝ)*((p.n:ℝ)^(1+545/576:ℝ)+(p.n:ℝ)*(m:ℝ))*((p.L:ℝ)+1)^2 := by
  have raw:=selected_signed_panel_nat_clock p m r l F c mn rn ln front
  have realRaw:(selectedSignedPanelClock p.n p.L m r l F:ℝ)≤
      ((100000000*(c+2):ℕ):ℝ)*((p.n:ℝ)*(m:ℝ)+(p.n:ℝ)*((phaseK p.n:ℝ)+2)^2)*((p.L:ℝ)+1)^2:=by exact_mod_cast raw
  have width:=phase_width_square_work p.n (by have:=p.order;omega)
  calc
    _ ≤((100000000*(c+2):ℕ):ℝ)*((p.n:ℝ)*(m:ℝ)+(p.n:ℝ)*((phaseK p.n:ℝ)+2)^2)*((p.L:ℝ)+1)^2:=realRaw
    _ ≤((100000000*(c+2):ℕ):ℝ)*((p.n:ℝ)*(m:ℝ)+972*(p.n:ℝ)^(1+545/576:ℝ))*((p.L:ℝ)+1)^2:=by gcongr
    _ ≤(972*((100000000*(c+2):ℕ):ℝ))*((p.n:ℝ)^(1+545/576:ℝ)+(p.n:ℝ)*(m:ℝ))*((p.L:ℝ)+1)^2:=by
      have sumBound:(p.n:ℝ)*(m:ℝ)+972*(p.n:ℝ)^(1+545/576:ℝ)≤
          972*((p.n:ℝ)^(1+545/576:ℝ)+(p.n:ℝ)*(m:ℝ)):=by
        nlinarith only [mul_nonneg (Nat.cast_nonneg p.n (α:=ℝ)) (Nat.cast_nonneg m (α:=ℝ))]
      have h:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sumBound
        (show (0:ℝ)≤((100000000*(c+2):ℕ):ℝ) by positivity))
        (show (0:ℝ)≤((p.L:ℝ)+1)^2 by positivity)
      simpa only [mul_assoc,mul_left_comm,mul_comm] using h
    _ =_:=by dsimp only [selectedPanelPhaseConstant];push_cast <;>ring

theorem selected_signed_panel_phase_clock_L11 (p : Parameters) (m r l F c : ℕ) (mn : m≤p.n)
    (rn : r≤phaseK p.n+1) (ln : l≤phaseK p.n+1) (front : Nat.clog 2 (F+1)≤c*(p.L+1)) :
    (selectedSignedPanelClock p.n p.L m r l F:ℝ)≤
      (4*(selectedPanelPhaseConstant c:ℝ))*((p.n:ℝ)^(1+545/576:ℝ)+(p.n:ℝ)*(m:ℝ))*(p.L:ℝ)^11 := by
  have H:(1:ℝ)≤p.L:=by exact_mod_cast p.level_positive
  have logcap:((p.L:ℝ)+1)^2≤4*(p.L:ℝ)^11:=by
    calc
      _ ≤(2*(p.L:ℝ))^2:=by gcongr;linarith
      _ =4*(p.L:ℝ)^2:=by ring
      _ ≤_:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ H (show 2≤11 by decide)) (by norm_num)
  calc
    _ ≤(selectedPanelPhaseConstant c:ℝ)*((p.n:ℝ)^(1+545/576:ℝ)+(p.n:ℝ)*(m:ℝ))*((p.L:ℝ)+1)^2:=
      selected_signed_panel_phase_clock p m r l F c mn rn ln front
    _ ≤(selectedPanelPhaseConstant c:ℝ)*((p.n:ℝ)^(1+545/576:ℝ)+(p.n:ℝ)*(m:ℝ))*(4*(p.L:ℝ)^11):=by gcongr
    _ =_:=by ring
#print axioms selected_signed_panel_nat_clock
#print axioms phase_width_square_work
#print axioms selected_signed_panel_phase_clock
#print axioms selected_signed_panel_phase_clock_L11
end NLARootBatch.ReferenceTransport
end

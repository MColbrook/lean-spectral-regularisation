module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetActualGramPriceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.LocalTarget
def singleTargetPrice(T k M s r:ℕ):ℕ:=
  (28*(T+1)+43)+1+
  ((T+1)*(1681*(27*Nat.clog 2 (k+1)+202)+16)+1681*(16*Nat.clog 2 (k+1)+66)+126+11*Nat.clog 2 (k+1))+1+
  (allGramFee ((T+1)*1681) (M*s) T k+(T+1)*(1681*(M*(14*s+67)+55+11*Nat.clog 2 (k+1))+20)+18*r+86)
theorem whole_query_price (T k M s r:ℕ)(rank:r≤M)(maxPos:1≤M)(order:1≤s)
    (depth:T≤M*s)(logarithm:Nat.clog 2 (k+1)≤M*s):
    singleTargetPrice T k M s r≤2000*((T+1)*1681*(M*s)+1)^2:=by
  let g:=T+1
  let L:=Nat.clog 2 (k+1)
  let cap:=M*s
  let G:=g*1681
  let m:=G*cap+1
  have positive:1≤cap:=Nat.mul_pos maxPos order
  have gm:1≤G:=by dsimp [G,g];omega
  have hM:M≤cap:=by simpa [cap] using Nat.mul_le_mul_left M order
  have hs:G≤G*cap:=by simpa using Nat.mul_le_mul_left G positive
  have hcap:cap≤G*cap:=by simpa using Nat.mul_le_mul_right cap gm
  have h1:G*L≤G*cap:=Nat.mul_le_mul_left G logarithm
  have h2:G*M≤G*cap:=Nat.mul_le_mul_left G hM
  have gpos:1≤g:=by dsimp [g];omega
  have gcap:1681*L≤G*cap:=calc
    1681*L≤G*L:=Nat.mul_le_mul_right L (by dsimp [G];omega)
    _≤G*cap:=h1
  have gr:G*cap=g*1681*(M*s):=rfl
  have sq:m≤m^2:=by simpa [pow_two] using Nat.le_mul_of_pos_right m (show 0<m by dsimp [m];omega)
  have gram:=actual_gram_price G cap T k gm positive depth logarithm
  let overhead:ℕ:=(28*g+43)+1+(g*(1681*(27*L+202)+16)+1681*(16*L+66)+126+11*L)+1+
    (g*(1681*(M*(14*s+67)+55+11*L)+20)+18*r+86)
  have price:singleTargetPrice T k M s r=allGramFee G cap T k+overhead:=by unfold singleTargetPrice overhead;dsimp [G,g,L,cap];ring
  have head:overhead≤1000*m:=by
    have h0:g≤G:=by dsimp [G];omega
    have rootFloor:1681≤G:=by dsimp [G];omega
    dsimp [overhead,m,G,cap] at *
    ring_nf at *
    omega
  change allGramFee G cap T k≤908*m^2 at gram
  rw [price];change allGramFee G cap T k+overhead≤2000*m^2
  omega
end NLARootBatch.LocalTarget
end

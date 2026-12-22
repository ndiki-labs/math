module
import all Erdos556External.TailReserveInequality
import all Erdos556.ReserveMonotonicity
import all Erdos556.ReservePools
import all Erdos556.RealReserveContext798

/-! Private #556, Christian Hissibini. Full J-return development support.
Faithful finite-choice bridge: badCount is the already proved count of
reserve choices meeting a marked pool fewer than3 times. Its upper bound
and without-replacement product estimate are proved here. Numerical
majorants alone are not an existence proof; actual pool recruitment and
coverage are still separate until the final consumer is connected.
-/
namespace Erdos556External.TailReserveCounting
open Erdos556 FiniteReserves BinomialCertificates ReserveMonotonicity
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem choose_zero (n : Nat) : chooseCount n 0=1 := by cases n <;> rfl

theorem choose_two_mul (n : Nat) : 2*chooseCount n 2=n*(n-1) := by
  cases n with
  | zero => rfl
  | succ n => simpa only [Nat.add_sub_cancel,chooseCount_one] using chooseCount_successor_mul n 1

theorem deletion_mul {n r : Nat} (positive : 0<n) (room : r≤n) :
    n*chooseCount (n-1) r=(n-r)*chooseCount n r := by
  cases n with
  | zero => omega
  | succ n =>
    cases r with
    | zero => simp only [Nat.sub_zero,choose_zero,Nat.mul_one]
    | succ r =>
      have step := chooseCount_successor_mul n r
      have pascal : chooseCount (n+1) (r+1)=chooseCount n (r+1)+chooseCount n r := rfl
      have first : (n+1)*chooseCount n (r+1)+(r+1)*chooseCount (n+1) (r+1)=
          (n+1)*chooseCount (n+1) (r+1) := by
        rw [step,← Nat.mul_add,← pascal]
      have second : ((n+1)-(r+1))*chooseCount (n+1) (r+1)+
          (r+1)*chooseCount (n+1) (r+1)=(n+1)*chooseCount (n+1) (r+1) := by
        rw [← Nat.add_mul,Nat.sub_add_cancel room]
      simpa only [Nat.add_sub_cancel] using Nat.add_right_cancel (first.trans second.symm)

theorem deletion_bound {n r p q : Nat} (room : r<n)
    (fraction : q*(n-r)≤p*n) :
    q*chooseCount (n-1) r≤p*chooseCount n r := by
  apply Nat.le_of_mul_le_mul_left (c:=n) ?_ (by omega)
  calc
    _ = q*(n*chooseCount (n-1) r) := by ring
    _ = (q*(n-r))*chooseCount n r := by rw [deletion_mul (by omega) (by omega)];ring
    _ ≤ (p*n)*chooseCount n r := Nat.mul_le_mul_right _ fraction
    _ = _ := by ring

theorem deletion_product {n r s p q : Nat} (room : r+s≤n)
    (fractions : ∀ i,i<s → q*(n-r-i)≤p*(n-i)) :
    q^s*chooseCount (n-s) r≤p^s*chooseCount n r := by
  revert room fractions
  induction s with
  | zero => intro _ _;simp
  | succ s ih =>
    intro room fractions
    have old := ih (by omega) (fun i hi => fractions i (by omega))
    have current := deletion_bound (n:=n-s) (r:=r) (p:=p) (q:=q) (by omega)
      (by simpa only [Nat.sub_sub,Nat.add_comm] using fractions s (by omega))
    have index : n-s-1=n-(s+1) := by omega
    rw [index] at current
    calc
      _ = q^s*(q*chooseCount (n-(s+1)) r) := by rw [pow_succ];ring
      _ ≤ q^s*(p*chooseCount (n-s) r) := Nat.mul_le_mul_left _ current
      _ = p*(q^s*chooseCount (n-s) r) := by ring
      _ ≤ p*(p^s*chooseCount n r) := Nat.mul_le_mul_left _ old
      _ = _ := by rw [pow_succ];ring

theorem bad_three_formula (n r c : Nat) (room : 2≤r) :
    badCount n r c 3=chooseCount (n-c) r+c*chooseCount (n-c) (r-1)+
      chooseCount c 2*chooseCount (n-c) (r-2) := by
  change (([0,1,2].map (fun j => if j≤r then
    chooseCount c j*chooseCount (n-c) (r-j) else 0)).sum)=_
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    if_pos (by omega : 0≤r),if_pos (by omega : 1≤r),if_pos room,
    choose_zero,chooseCount_one,Nat.sub_zero,Nat.one_mul,Nat.add_zero]
  omega

theorem pascal_twice (a b : Nat) :
    chooseCount (a+2) (b+2)=chooseCount a (b+2)+2*chooseCount a (b+1)+chooseCount a b := by
  change chooseCount (a+1) (b+2)+chooseCount (a+1) (b+1)=_
  change (chooseCount a (b+2)+chooseCount a (b+1))+
    (chooseCount a (b+1)+chooseCount a b)=_
  omega

theorem bad_three_upper (n r c : Nat) (selected : 2≤r) (marked : 2≤c) :
    badCount n r c 3≤chooseCount c 2*chooseCount (n-c+2) r := by
  have one : 1≤chooseCount c 2 := chooseCount_positive c 2 marked
  have twice : c≤2*chooseCount c 2 := by
    calc
      c = c*1 := by omega
      _ ≤ c*(c-1) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := (choose_two_mul c).symm
  have formula := pascal_twice (n-c) (r-2)
  have same : r-2+2=r := by omega
  have middle : r-2+1=r-1 := by omega
  rw [same,middle] at formula
  rw [bad_three_formula n r c selected,formula]
  calc
    _ ≤ chooseCount c 2*chooseCount (n-c) r+(2*chooseCount c 2)*chooseCount (n-c) (r-1)+
        chooseCount c 2*chooseCount (n-c) (r-2) :=
      Nat.add_le_add_right (Nat.add_le_add (by simpa using Nat.mul_le_mul_right (chooseCount (n-c) r) one)
        (Nat.mul_le_mul_right _ twice)) _
    _ = _ := by ring

#print axioms Erdos556External.TailReserveCounting.deletion_product
#print axioms Erdos556External.TailReserveCounting.bad_three_upper


def freeOrder (m : Nat) := 53*m/20-8
def baseline (m : Nat) := TailJGeometry.sideLower m-137

theorem parameters {m n : Nat} (tail : 1499≤m) (actual : baseline m≤n) :
    461≤TailReserveInequality.marks m ∧ TailReserveInequality.marks m≤n ∧
      2≤n-freeOrder m ∧ TailReserveInequality.marks m-2≤freeOrder m ∧
      freeOrder m≤n ∧ 1000*freeOrder m≤949*n ∧
      1000*(freeOrder m-229)≤946*(n-229) := by
  unfold baseline TailJGeometry.sideLower at actual
  unfold TailReserveInequality.marks freeOrder
  omega

theorem two_block_product {m n : Nat} (tail : 1499≤m) (actual : baseline m≤n) :
    1000^(TailReserveInequality.marks m-2)*
      chooseCount (n-(TailReserveInequality.marks m-2)) (n-freeOrder m)≤
    949^229*946^(TailReserveInequality.marks m-231)*chooseCount n (n-freeOrder m) := by
  obtain ⟨marksLarge,marksBound,reserveRoom,freeRoom,freeBound,firstRatio,lateRatio⟩ := parameters tail actual
  let r := n-freeOrder m
  let k := TailReserveInequality.marks m-231
  have first := deletion_product (n:=n) (r:=r) (s:=229) (p:=949) (q:=1000) (by dsimp [r];omega)
    (by
      intro i hi
      dsimp only [r]
      have small : i≤freeOrder m := by omega
      omega)
  have late := deletion_product (n:=n-229) (r:=r) (s:=k) (p:=946) (q:=1000) (by dsimp [r,k];omega)
    (by
      intro i hi
      dsimp only [r]
      have small : 229+i≤freeOrder m := by dsimp only [k] at hi;omega
      omega)
  have exponents : TailReserveInequality.marks m-2=229+k := by dsimp [k];omega
  have deletion : n-(TailReserveInequality.marks m-2)=(n-229)-k := by rw [exponents,Nat.sub_sub]
  change 1000^(TailReserveInequality.marks m-2)*
      chooseCount (n-(TailReserveInequality.marks m-2)) r≤949^229*946^k*chooseCount n r
  calc
    _ = 1000^229*(1000^k*chooseCount ((n-229)-k) r) := by rw [deletion,exponents,pow_add];ring
    _ ≤ 1000^229*(946^k*chooseCount (n-229) r) := Nat.mul_le_mul_left _ late
    _ = 946^k*(1000^229*chooseCount (n-229) r) := by ring
    _ ≤ 946^k*(949^229*chooseCount n r) := Nat.mul_le_mul_left _ first
    _ = _ := by ring

theorem strict_coefficient {m : Nat} (tail : 1499≤m) :
    chooseCount (ReserveWindow798.witnessOrder m) 2*chooseCount (TailReserveInequality.marks m) 2*
      949^229*946^(TailReserveInequality.marks m-231)<1000^(TailReserveInequality.marks m-2) := by
  have doubled : 4*(chooseCount (ReserveWindow798.witnessOrder m) 2*chooseCount (TailReserveInequality.marks m) 2)=
      ReserveWindow798.witnessOrder m*(ReserveWindow798.witnessOrder m-1)*
        TailReserveInequality.marks m*(TailReserveInequality.marks m-1) := by
    calc
      _ = (2*chooseCount (ReserveWindow798.witnessOrder m) 2)*(2*chooseCount (TailReserveInequality.marks m) 2) := by ring
      _ = _ := by rw [choose_two_mul,choose_two_mul];ring
  have scaled : 4*(chooseCount (ReserveWindow798.witnessOrder m) 2*chooseCount (TailReserveInequality.marks m) 2*
      949^229*946^(TailReserveInequality.marks m-231))<4*1000^(TailReserveInequality.marks m-2) := by
    calc
      _ = (4*(chooseCount (ReserveWindow798.witnessOrder m) 2*chooseCount (TailReserveInequality.marks m) 2))*
        949^229*946^(TailReserveInequality.marks m-231) := by ring
      _ = _ := by rw [doubled]
      _ < _ := TailReserveInequality.strict_union_majorant tail
  apply Nat.lt_of_not_ge
  intro opposite
  exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left 4 opposite)) scaled

theorem strict_bad_count {m n : Nat} (tail : 1499≤m) (actual : baseline m≤n) :
    chooseCount (ReserveWindow798.witnessOrder m) 2*
      badCount n (n-freeOrder m) (TailReserveInequality.marks m) 3<chooseCount n (n-freeOrder m) := by
  obtain ⟨marksLarge,marksBound,reserveRoom,freeRoom,freeBound,firstRatio,lateRatio⟩ := parameters tail actual
  let c := TailReserveInequality.marks m
  let r := n-freeOrder m
  let g := chooseCount (ReserveWindow798.witnessOrder m) 2
  have upper := bad_three_upper n r c reserveRoom (by dsimp [c];omega)
  have product := two_block_product tail actual
  have strict := strict_coefficient tail
  have correctIndex : n-c+2=n-(c-2) := by dsimp only [c];omega
  have scaled : 1000^(c-2)*(g*badCount n r c 3)<1000^(c-2)*chooseCount n r := by
    calc
      _ ≤ 1000^(c-2)*(g*(chooseCount c 2*chooseCount (n-c+2) r)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ upper)
      _ = (g*chooseCount c 2)*(1000^(c-2)*chooseCount (n-(c-2)) r) := by rw [correctIndex];ring
      _ ≤ (g*chooseCount c 2)*(949^229*946^(c-231)*chooseCount n r) := Nat.mul_le_mul_left _ product
      _ = (g*chooseCount c 2*949^229*946^(c-231))*chooseCount n r := by ring
      _ < 1000^(c-2)*chooseCount n r :=
        Nat.mul_lt_mul_of_pos_right strict (chooseCount_positive n r (by dsimp [r];omega))
  apply Nat.lt_of_not_ge
  intro opposite
  exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left (1000^(c-2)) opposite)) scaled

#print axioms Erdos556External.TailReserveCounting.strict_bad_count

theorem reserve_from_actual_pools {V : Type} [DecidableEq V] {m t : Nat}
    (tail : 1499≤m) (vertices : List V) (distinct : vertices.Nodup)
    (actual : baseline m≤vertices.length) (pools : Fin t → List V)
    (poolDistinct : ∀ i,(pools i).Nodup) (subset : ∀ i,pools i ⊆ vertices)
    (enough : ∀ i,TailReserveInequality.marks m≤(pools i).length)
    (count : t≤chooseCount (ReserveWindow798.witnessOrder m) 2) :
    ∃ reserve : List V,reserve.Nodup ∧ reserve ⊆ vertices ∧
      reserve.length=vertices.length-freeOrder m ∧
      (DistinctRepresentatives.available vertices reserve).length=freeOrder m ∧
      ∀ i,3≤(reserve.filter (fun x => decide (x∈pools i))).length := by
  have strict : (List.ofFn (fun _ : Fin t =>
      badFast vertices.length (vertices.length-freeOrder m) (TailReserveInequality.marks m) 3)).sum<
      chooseFast vertices.length (vertices.length-freeOrder m) := by
    rw [ReservePools.sum_ofFn_const,badFast_correct,chooseFast_correct]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ count) (strict_bad_count tail actual)
  obtain ⟨reserve,reserveDistinct,reserveSubset,size,met⟩ := ReservePools.reserve_from_pools
    vertices distinct (vertices.length-freeOrder m) pools (fun _ => TailReserveInequality.marks m)
      (fun _ => 3) poolDistinct subset enough strict
  have free := RealReserveContext798.available_length_exact vertices reserve distinct reserveDistinct reserveSubset
  obtain ⟨_,_,_,_,room,_,_⟩ := parameters tail actual
  refine ⟨reserve,reserveDistinct,reserveSubset,size,?_,met⟩
  omega

#print axioms Erdos556External.TailReserveCounting.reserve_from_actual_pools
end Erdos556External.TailReserveCounting

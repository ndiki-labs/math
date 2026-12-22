module
import Lean

/-! Christian Hissibini, private. Reflected type counts for a
seven-rim in the dense C5 reduction. The table enumerates the
multiplicities of fifteen attachment types on a shore. -/
namespace Erdos556External.C5SevenRimProfiles

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

def labels : List Nat := [0,1,2,4,8,16,32,64,66,5,10,20,40,80,33]

def positions : List Nat := List.range 7

def pop (x : Nat) : Nat := (positions.filter (fun j=>x.testBit j)).length

def rimDegree (m i : Nat) : Nat :=
  (if m.testBit ((i+6)%7) then 1 else 0)+(if m.testBit ((i+1)%7) then 1 else 0)

def free (m : Nat) : Nat :=
  positions.foldl (fun t i=>if m.testBit i && decide (rimDegree m i=0) then t ||| (1<<<i) else t) 0

def masks : List Nat := [3,5,6,9,10,11,12,13,17,18,19,20,21,22,24,25,26,27,33,34,35,36,37,38,40,41,42,43,44,45,48,49,50,51,52,53,54,65,66,68,69,70,72,73,74,76,77,80,81,82,84,85,86,88,89,90,96,98,100,102,104,106,108]

theorem masks_exact : masks=(List.range 128).filter (fun m=>
    decide (2≤pop m) && positions.all (fun i=>!m.testBit i || decide (rimDegree m i≤1))) := by
  decide +kernel

def fit (a b : Nat) : Bool :=
  positions.all (fun i=>!a.testBit i || positions.all (fun j=>
    !b.testBit j || decide (let d := (j+7-i)%7
                            4≤if d%2=0 then d else 7-d)))

def compatible (a : List Nat) (b : Nat) : Nat :=
  (((labels.zip a).filter (fun p=>fit p.1 b)).map Prod.snd).sum

def contacts (a : List Nat) : Nat :=
  ((labels.zip a).map (fun p=>pop p.1*p.2)).sum

def allWeights (a : List Nat) : List Nat :=
  labels.map (fun b=>pop b+compatible a b)

def harmless (m : Nat) (row : List Nat) : Nat :=
  (((labels.zip row).filter (fun p=> (m &&& p.1)==0)).map Prod.snd).sum

def representatives (m : Nat) (row : List Nat) : Nat :=
  ((labels.zip row).filter (fun p=>
    decide (0<p.2) && decide (pop (m &&& p.1)=1))).foldl
      (fun s p=>s ||| (free m &&& p.1)) 0

def checkedMask (m : Nat) (row : List Nat) : Bool :=
  decide (9≤pop m+harmless m row+pop (representatives m row))

def matchOnShore (row : List Nat) : Bool :=
  masks.any (fun m=>checkedMask m row)

def weighted (weights row : List Nat) : Nat :=
  (List.zipWith (·*·) weights row).sum

def maximum : List Nat→Nat
  | [] => 0
  | w::ws => max w (maximum ws)

theorem weighted_bound (weights row : List Nat) :
    weighted weights row≤maximum weights*row.sum := by
  induction weights generalizing row with
  | nil => simp [weighted]
  | cons w ws ih =>
    cases row with
    | nil => simp [weighted]
    | cons x xs =>
      change w*x+weighted ws xs≤max w (maximum ws)*(x+xs.sum)
      rw [Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
        (Nat.le_trans (ih xs) (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)))

def enumerate : Nat→Nat→List (List Nat)
  | 0,n => if n=0 then [[]] else []
  | k+1,n => (List.range (n+1)).flatMap (fun a=>(enumerate k (n-a)).map (a::·))

theorem enumerate_covers (row : List Nat) :
    row∈enumerate row.length row.sum := by
  induction row with
  | nil => simp [enumerate]
  | cons a tail ih =>
    apply List.mem_flatMap.mpr
    refine ⟨a,List.mem_range.mpr (by simp;omega),?_⟩
    apply List.mem_map.mpr
    exact ⟨tail,by simpa [Nat.add_sub_cancel_left] using ih,rfl⟩

def accepts : List Nat→List Nat→Nat→Nat→Bool
  | weights,assigned,budget,cost =>
    if cost+maximum weights*budget<39 then true
    else
      match weights with
      | [] => matchOnShore assigned.reverse
      | w::ws => (List.range (budget+1)).all (fun count=>
           accepts ws (count::assigned) (budget-count) (cost+w*count))

private theorem enough (weights row : List Nat) (budget cost : Nat)
    (amount : row.sum=budget) (strong : 39≤cost+weighted weights row) :
    ¬cost+maximum weights*budget<39 := by
  intro small
  have bound := weighted_bound weights row
  rw [amount] at bound
  omega

theorem accepts_sound (weights row assigned : List Nat) (budget cost : Nat)
    (width : weights.length=row.length) (amount : row.sum=budget)
    (strong : 39≤cost+weighted weights row) (yes : accepts weights assigned budget cost=true) :
    matchOnShore (assigned.reverse++row)=true := by
  induction weights generalizing row assigned budget cost with
  | nil =>
    cases row with
    | nil =>
      have room := enough [] [] budget cost amount strong
      simpa only [accepts,ite_eq_right room,List.append_nil] using yes
    | cons x xs => simp at width
  | cons w ws ih =>
    cases row with
    | nil => simp at width
    | cons x xs =>
      have budget' : xs.sum=budget-x := by
        change x+xs.sum=budget at amount
        omega
      have fit : x∈List.range (budget+1) := List.mem_range.mpr (by
        change x+xs.sum=budget at amount
        omega)
      have room := enough (w::ws) (x::xs) budget cost amount strong
      have selected : accepts ws (x::assigned) (budget-x) (cost+w*x)=true :=
        List.all_eq_true.mp (by simpa only [accepts,ite_eq_right room] using yes) x fit
      have width' : ws.length=xs.length := Nat.succ.inj width
      have needed : 39≤(cost+w*x)+weighted ws xs := by
        change 39≤cost+(w*x+weighted ws xs) at strong
        omega
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using
        ih xs (x::assigned) (budget-x) (cost+w*x) width' budget' needed selected

def coversProfile (n : Nat) (A : List Nat) : Bool :=
  matchOnShore A || accepts (allWeights A) [] (10-n) (contacts A)

def allProfiles (n : Nat) : Bool :=
  (enumerate 15 n).all (coversProfile n)

theorem covered (n : Nat) (A B : List Nat)
    (aSize : A.length=15) (bSize : B.length=15) (aSum : A.sum=n) (bSum : B.sum=10-n)
    (strong : 39≤contacts A+weighted (allWeights A) B) (cert : allProfiles n=true) :
    matchOnShore A=true ∨ matchOnShore B=true := by
  have selected := enumerate_covers A
  rw [aSize,aSum] at selected
  have hit := List.all_eq_true.mp cert A selected
  rcases Bool.or_eq_true_iff.mp hit with left | right
  · exact .inl left
  have width : (allWeights A).length=B.length := by simp [allWeights,labels,bSize]
  have selectedB := accepts_sound (allWeights A) B [] (10-n) (contacts A) width bSum strong right
  exact .inr selectedB

#print axioms covered

end Erdos556External.C5SevenRimProfiles

module
import all Erdos556External.CoupledOddBand798

/-! Private necessary numeric candidate for
LowerCoupledOddBand701.annexA_extension. Christian Hissibini.
The old525-entry root table is deliberately not read outside its domain.
All97 roots below are certified by consecutive-square inequalities,
then identified with Nat.sqrt on this exact domain.
The g,d,f formulas and generic path q are reused at their unchanged types.
These finite numeric contracts alone prove no graph or Ramsey conclusion.
-/
namespace Erdos556External.LowerCoupledProfiles701
open Erdos556 ReserveWindow798 BinomialCertificates
set_option autoImplicit false

private def roots : List Nat := [1321, 1323, 1325, 1327, 1329, 1331, 1333, 1335, 1336, 1338, 1340, 1342, 1344, 1346, 1348, 1350, 1351, 1353, 1355, 1357, 1359, 1361, 1363, 1365, 1367, 1368, 1370, 1372, 1374, 1376, 1378, 1380, 1382, 1384, 1385, 1387, 1389, 1391, 1393, 1395, 1397, 1399, 1401, 1402, 1404, 1406, 1408, 1410, 1412, 1414, 1416, 1417, 1419, 1421, 1423, 1425, 1427, 1429, 1431, 1433, 1434, 1436, 1438, 1440, 1442, 1444, 1446, 1448, 1450, 1451, 1453, 1455, 1457, 1459, 1461, 1463, 1465, 1467, 1468, 1470, 1472, 1474, 1476, 1478, 1480, 1482, 1483, 1485, 1487, 1489, 1491, 1493, 1495, 1497, 1499, 1500, 1502]
def root (m : Nat) := roots.getD (m-701) 0
def L (m : Nat) := m+root m-1
def cutSum (m : Nat) := 4*m+root m
def ordinaryMarked (m : Nat) := 39*m/100-98
def pivotMarked (m : Nat) := 78*m/100-99
def baseline (m : Nat) := L m-98
def reserveSize (m : Nat) := baseline m-freeOrder m

def ReserveValid (m : Nat) : Prop :=
  98≤L m ∧ root m*root m≤32*m*m/9 ∧ 32*m*m/9<(root m+1)*(root m+1) ∧
  reserveSize m≤baseline m ∧ ordinaryMarked m≤baseline m ∧ pivotMarked m≤baseline m ∧
  3≤reserveSize m+1 ∧ 1≤ordinaryMarked m ∧ 2≤pivotMarked m ∧
  baseline m+1≤ordinaryMarked m*(reserveSize m+1) ∧
  2*(baseline m+1)≤pivotMarked m*(reserveSize m+1) ∧
  reserveSize m+freeOrder m=baseline m ∧
  ordinaryEvents m*badFast (baseline m) (reserveSize m) (ordinaryMarked m) 2+
    3*badFast (baseline m) (reserveSize m) (pivotMarked m) 3<
      chooseFast (baseline m) (reserveSize m)
instance (m : Nat) : Decidable (ReserveValid m) := inferInstanceAs (Decidable (_ ∧ _))

def IncidenceValid (m : Nat) : Prop :=
  280200*m<48000*cutSum m ∧ 2340*m+1434000<1000*cutSum m ∧
  4340*m+970000<1000*cutSum m ∧ 406*(2*m-witnessOrder m)<98*cutSum m ∧
  m+SourceParityAttachments798.cliqueCeiling m+2≤L m
instance (m : Nat) : Decidable (IncidenceValid m) := inferInstanceAs (Decidable (_ ∧ _))

def maxMissing (m : Nat) := 2*m+1-SourceParityAttachments798.cliqueCeiling m
def dOrder (m : Nat) := min m (L m-2*m)
def wOrder (m : Nat) := min m (2*witnessOrder m-maxMissing m)
def gapOrder (m : Nat) := 2*m+1-dOrder m-wOrder m

def CliqueValid (m : Nat) : Prop :=
  2≤m ∧ 0<maxMissing m ∧ 0<gapOrder m ∧
  gapOrder m+1≤dOrder m ∧ 2*gapOrder m+1≤wOrder m ∧
  wOrder m≤m ∧ dOrder m≤m ∧ dOrder m+wOrder m+gapOrder m=2*m+1 ∧
  2*m+gapOrder m≤L m ∧ m+1≤dOrder m+wOrder m ∧
  dOrder m+2*m≤L m ∧ wOrder m+maxMissing m≤2*witnessOrder m
instance (m : Nat) : Decidable (CliqueValid m) := inferInstanceAs (Decidable (_ ∧ _))

-- q, firstOrder and b have no root-table dependency.
open CoupledWindowProfiles798 (q firstOrder b CallValid)
def redInput (m previous : Nat) := L m-(witnessOrder m-3-previous)
def greenInput (m previous : Nat) := L m-(witnessOrder m-5-previous)
def redCount (m previous : Nat) := q m (redInput m previous)-(gap m+4)
def greenCount (m previous : Nat) := q m (greenInput m previous)-(gap m+8)
def stage (m : Nat) : Nat → Nat × Nat
  | 0 => let r := redCount m (b m);(r,greenCount m r)
  | i+1 => let r := redCount m (stage m i).2;(r,greenCount m r)
def previous (m i : Nat) := if i=0 then b m else (stage m (i-1)).2
def margin (m : Nat) := min (stage m 2).1 (stage m 2).2
def number (m : Nat) := (margin m-17)/4

def RowValid (m i : Nat) : Prop :=
  CallValid m (redInput m (previous m i)) (gap m+4) ∧
  CallValid m (greenInput m (stage m i).1) (gap m+8) ∧
  witnessOrder m-3≤2*previous m i ∧ witnessOrder m-5≤2*(stage m i).1
instance (m i : Nat) : Decidable (RowValid m i) := inferInstanceAs (Decidable (_ ∧ _))

def WindowValid (m : Nat) : Prop :=
  9≤witnessOrder m ∧ CallValid m (freeOrder m) (gap m) ∧ 4≤b m ∧
  (∀ i : Fin 3,RowValid m i.val) ∧
  witnessOrder m-5≤(stage m 2).1 ∧ witnessOrder m-3≤(stage m 2).2 ∧
  0<number m ∧ 4*number m+17≤margin m ∧ gap m+11≤6*number m ∧
  (gap m+16)/6+1≤witnessOrder m-6 ∧
  max (m+1) (gap m+13)≤2*margin m ∧ gap m+11≤L m-(9*m+4)/5
instance (m : Nat) : Decidable (WindowValid m) := inferInstanceAs (Decidable (_ ∧ _))

def Valid (m : Nat) : Prop := ReserveValid m ∧ IncidenceValid m ∧ CliqueValid m ∧ WindowValid m
instance (m : Nat) : Decidable (Valid m) := inferInstanceAs (Decidable (_ ∧ _))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
private theorem profiles_check : ∀ i : Fin 97,Valid (701+i.val) := by decide

theorem valid_profile {m : Nat} (lower : 701≤m) (upper : m≤797) : Valid m := by
  have actual := profiles_check ⟨m-701,by omega⟩
  have same : 701+(m-701)=m := by omega
  rw [same] at actual
  exact actual

theorem root_correct (m : Nat) (lower : 701≤m) (upper : m≤797) :
    root m=Nat.sqrt (32*m*m/9) := by
  have profile := (valid_profile lower upper).1
  have below := profile.2.1
  have above := profile.2.2.1
  have actualBelow := Nat.sqrt_le (32*m*m/9)
  have actualAbove : 32*m*m/9<
      (Nat.sqrt (32*m*m/9)+1)*(Nat.sqrt (32*m*m/9)+1) := Nat.lt_succ_sqrt (32*m*m/9)
  by_cases small : root m<Nat.sqrt (32*m*m/9)
  · have le : root m+1≤Nat.sqrt (32*m*m/9) := by omega
    have bound := (Nat.mul_le_mul le le).trans actualBelow
    omega
  · by_cases large : Nat.sqrt (32*m*m/9)<root m
    · have le : Nat.sqrt (32*m*m/9)+1≤root m := by omega
      have bound := (Nat.mul_le_mul le le).trans below
      omega
    · omega

#check valid_profile
#print axioms valid_profile
#check root_correct
#print axioms root_correct
end Erdos556External.LowerCoupledProfiles701

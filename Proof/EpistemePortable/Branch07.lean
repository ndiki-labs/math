module
public import EpistemePortable.Statement
import all TeamC14
import all TeamC30
import all TeamC18
import all TeamC32
import all TeamC12
import all OddRange135
import all OddRange141
import all TeamC46
import all OddRange131
import all Erdos556External.OddFiniteBand225Checks
import all Erdos556External.OddRamsey175Through207
import all Erdos556External.OddRange155
import all TeamC48
import all TeamC7
import all Erdos556External.OddRange167
import all Erdos556External.OddRange209
import all TeamC10
import all Erdos556External.OddRange145
import all Erdos556External.OddRange147
import all Erdos556External.OddRange151
import all Erdos556External.OddRange153
import all Erdos556External.Odd223Ramsey
import all TeamC50
import all Erdos556External.OddAdaptiveBand257
import all TeamC52
import all TeamC54
import all TeamC58
import all TeamC56
import all Erdos556External.OddShortRampRamsey
import all Erdos556External.Odd188Ramsey
import all Erdos556External.EvenModerateBand

namespace EpistemePortable.Branch07
open Erdos556
set_option autoImplicit false

public theorem case151 : EpistemePortable.RamseyProperty 7 25 := Erdos556External.TeamC7.ramsey
#print axioms case151

public theorem case157 : EpistemePortable.RamseyProperty 10 37 := Erdos556External.TeamC10.ramsey
#print axioms case157

public theorem case160 : EpistemePortable.RamseyProperty 12 45 := Erdos556External.TeamC12.ramsey
#print axioms case160

public theorem case163 : EpistemePortable.RamseyProperty 14 53 := Erdos556External.TeamC14.ramsey
#print axioms case163

public theorem case169 : EpistemePortable.RamseyProperty 18 69 := Erdos556External.TeamC18.ramsey
#print axioms case169

public theorem case194 : ∀ n : Nat, 94 ≤ n → n ≤ 230 → n % 2 = 0 → EpistemePortable.RamseyProperty n (4*n-3) := Erdos556External.EvenModerateBand.ramsey
#print axioms case194

public theorem case225 : EpistemePortable.RamseyProperty 58 229 := Erdos556External.TeamC58.ramsey
#print axioms case225

public theorem case228 : EpistemePortable.RamseyProperty 56 221 := Erdos556External.TeamC56.ramsey
#print axioms case228

public theorem case231 : EpistemePortable.RamseyProperty 54 213 := Erdos556External.TeamC54.ramsey
#print axioms case231

public theorem case234 : EpistemePortable.RamseyProperty 52 205 := Erdos556External.TeamC52.ramsey
#print axioms case234

public theorem case237 : EpistemePortable.RamseyProperty 50 197 := Erdos556External.TeamC50.ramsey
#print axioms case237

public theorem case240 : EpistemePortable.RamseyProperty 48 189 := Erdos556External.TeamC48.ramsey
#print axioms case240

public theorem case243 : EpistemePortable.RamseyProperty 46 181 := Erdos556External.TeamC46.ramsey
#print axioms case243

public theorem case264 : EpistemePortable.RamseyProperty 32 125 := Erdos556External.TeamC32.ramsey
#print axioms case264

public theorem case267 : EpistemePortable.RamseyProperty 30 117 := Erdos556External.TeamC30.ramsey
#print axioms case267

public theorem case271 : ∀ n : Nat, 377≤n → n≤581 → n%2=1 → EpistemePortable.RamseyProperty n (4*n-3) := Erdos556External.Odd188Ramsey.ramsey_extension
#print axioms case271

public theorem case274 : ∀ n : Nat, 369≤n → n≤375 → n%2=1 → EpistemePortable.RamseyProperty n (4*n-3) := Erdos556External.OddShortRampRamsey.ramsey_extension
#print axioms case274

public theorem case277 : ∀ n : Nat, 257≤n → n≤367 → n%2=1 → EpistemePortable.RamseyProperty n (4*n-3) := Erdos556External.OddAdaptiveBand257.ramsey_extension
#print axioms case277

public theorem case280 : ∀ n : Nat, 225≤n → n≤255 → n%2=1 → EpistemePortable.RamseyProperty n (4*n-3) := Erdos556External.OddFiniteBand225Checks.ramsey_extension
#print axioms case280

public theorem case284 : EpistemePortable.RamseyProperty 223 889 := Erdos556External.Odd223Ramsey.ramsey
#print axioms case284

public theorem case286 : ∀ n : Nat, 209≤n → n≤221 → n%2=1 → EpistemePortable.RamseyProperty n (4*n-3) := Erdos556External.OddRange209.ramsey_extension
#print axioms case286

public theorem case289 : ∀ n : Nat, 175≤n → n≤207 → n%2=1 → EpistemePortable.RamseyProperty n (4*n-3) := Erdos556External.OddRamsey175Through207.ramsey_extension
#print axioms case289

public theorem case292 : ∀ n : Nat, 155≤n → n≤165 → n%2=1 → EpistemePortable.RamseyProperty n (4*n-3) := Erdos556External.OddRange155.ramsey_extension
#print axioms case292

public theorem case295 : ∀ n : Nat, 167≤n → n≤173 → n%2=1 → EpistemePortable.RamseyProperty n (4*n-3) := Erdos556External.OddRange167.ramsey_extension
#print axioms case295

public theorem case298 : ∀ n : Nat, 153≤n → n≤153 → n%2=1 → EpistemePortable.RamseyProperty n (4*n-3) := Erdos556External.OddRange153.ramsey_extension
#print axioms case298

public theorem case301 : ∀ n : Nat, 151≤n → n≤151 → n%2=1 → EpistemePortable.RamseyProperty n (4*n-3) := Erdos556External.OddRange151.ramsey_extension
#print axioms case301

public theorem case304 : ∀ n : Nat, 147≤n → n≤149 → n%2=1 → EpistemePortable.RamseyProperty n (4*n-3) := Erdos556External.OddRange147.ramsey_extension
#print axioms case304

public theorem case307 : ∀ n : Nat, 145≤n → n≤145 → n%2=1 → EpistemePortable.RamseyProperty n (4*n-3) := Erdos556External.OddRange145.ramsey_extension
#print axioms case307

public theorem case310 : ∀ n : Nat, 141≤n → n≤143 → n%2=1 → EpistemePortable.RamseyProperty n (4*n-3) := Erdos556External.OddRange141.ramsey_extension
#print axioms case310

public theorem case313 : ∀ n : Nat, 135≤n → n≤139 → n%2=1 → EpistemePortable.RamseyProperty n (4*n-3) := Erdos556External.OddRange135.ramsey_extension
#print axioms case313

public theorem case316 : ∀ n : Nat, 131≤n → n≤133 → n%2=1 → EpistemePortable.RamseyProperty n (4*n-3) := Erdos556External.OddRange131.ramsey_extension
#print axioms case316

end EpistemePortable.Branch07

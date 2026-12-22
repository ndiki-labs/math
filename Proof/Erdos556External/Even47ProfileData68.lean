module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 68. -/
namespace Erdos556External.Even47ProfileData68

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<271 then
    if s<135 then
      if s<67 then
        if s<33 then
          if s<16 then
            if s<8 then
              if s<4 then
                if s<2 then
                  0+0*(s-0)
                else
                  1+2*(s-2)
              else
                if s<6 then
                  6+4*(s-4)
                else
                  15+6*(s-6)
            else
              if s<12 then
                if s<10 then
                  28+8*(s-8)
                else
                  45+10*(s-10)
              else
                if s<14 then
                  66+12*(s-12)
                else
                  91+14*(s-14)
          else
            if s<24 then
              if s<20 then
                if s<18 then
                  120+16*(s-16)
                else
                  153+18*(s-18)
              else
                if s<22 then
                  190+20*(s-20)
                else
                  231+22*(s-22)
            else
              if s<28 then
                if s<26 then
                  276+24*(s-24)
                else
                  325+26*(s-26)
              else
                if s<30 then
                  378+28*(s-28)
                else
                  if s<31 then
                    435
                  else
                    465+31*(s-31)
        else
          if s<50 then
            if s<41 then
              if s<37 then
                if s<35 then
                  528+33*(s-33)
                else
                  595+35*(s-35)
              else
                if s<39 then
                  666+37*(s-37)
                else
                  741+39*(s-39)
            else
              if s<45 then
                if s<43 then
                  820+41*(s-41)
                else
                  903+43*(s-43)
              else
                if s<47 then
                  990+45*(s-45)
                else
                  if s<48 then
                    1081
                  else
                    1128+48*(s-48)
          else
            if s<58 then
              if s<54 then
                if s<52 then
                  1225+50*(s-50)
                else
                  1326+52*(s-52)
              else
                if s<56 then
                  1431+54*(s-54)
                else
                  1540+56*(s-56)
            else
              if s<62 then
                if s<60 then
                  1653+58*(s-58)
                else
                  1770+60*(s-60)
              else
                if s<64 then
                  1891+62*(s-62)
                else
                  if s<65 then
                    2016
                  else
                    2080+65*(s-65)
      else
        if s<101 then
          if s<84 then
            if s<75 then
              if s<71 then
                if s<69 then
                  2211+67*(s-67)
                else
                  2346+69*(s-69)
              else
                if s<73 then
                  2485+71*(s-71)
                else
                  2628+73*(s-73)
            else
              if s<79 then
                if s<77 then
                  2775+75*(s-75)
                else
                  2926+77*(s-77)
              else
                if s<81 then
                  3081+79*(s-79)
                else
                  if s<82 then
                    3240
                  else
                    3321+82*(s-82)
          else
            if s<92 then
              if s<88 then
                if s<86 then
                  3486+84*(s-84)
                else
                  3655+86*(s-86)
              else
                if s<90 then
                  3828+88*(s-88)
                else
                  4005+90*(s-90)
            else
              if s<96 then
                if s<94 then
                  4186+92*(s-92)
                else
                  4371+94*(s-94)
              else
                if s<98 then
                  4560+96*(s-96)
                else
                  if s<99 then
                    4753
                  else
                    4851+99*(s-99)
        else
          if s<118 then
            if s<109 then
              if s<105 then
                if s<103 then
                  5050+101*(s-101)
                else
                  5253+103*(s-103)
              else
                if s<107 then
                  5460+105*(s-105)
                else
                  5671+107*(s-107)
            else
              if s<113 then
                if s<111 then
                  5886+109*(s-109)
                else
                  6105+111*(s-111)
              else
                if s<115 then
                  6328+113*(s-113)
                else
                  if s<116 then
                    6555
                  else
                    6670+116*(s-116)
          else
            if s<126 then
              if s<122 then
                if s<120 then
                  6903+118*(s-118)
                else
                  7140+120*(s-120)
              else
                if s<124 then
                  7381+122*(s-122)
                else
                  7626+124*(s-124)
            else
              if s<130 then
                if s<128 then
                  7875+126*(s-126)
                else
                  8128+128*(s-128)
              else
                if s<132 then
                  8385+130*(s-130)
                else
                  if s<133 then
                    8646
                  else
                    8778+133*(s-133)
    else
      if s<203 then
        if s<169 then
          if s<152 then
            if s<143 then
              if s<139 then
                if s<137 then
                  9045+1*(s-135)
                else
                  9048+3*(s-137)
              else
                if s<141 then
                  9055+5*(s-139)
                else
                  9066+7*(s-141)
            else
              if s<147 then
                if s<145 then
                  9081+9*(s-143)
                else
                  9100+11*(s-145)
              else
                if s<149 then
                  9123+13*(s-147)
                else
                  if s<150 then
                    9150
                  else
                    9165+16*(s-150)
          else
            if s<160 then
              if s<156 then
                if s<154 then
                  9198+18*(s-152)
                else
                  9235+20*(s-154)
              else
                if s<158 then
                  9276+22*(s-156)
                else
                  9321+24*(s-158)
            else
              if s<164 then
                if s<162 then
                  9370+26*(s-160)
                else
                  9423+28*(s-162)
              else
                if s<166 then
                  9480+30*(s-164)
                else
                  if s<167 then
                    9541
                  else
                    9573+33*(s-167)
        else
          if s<186 then
            if s<177 then
              if s<173 then
                if s<171 then
                  9640+35*(s-169)
                else
                  9711+37*(s-171)
              else
                if s<175 then
                  9786+39*(s-173)
                else
                  9865+41*(s-175)
            else
              if s<181 then
                if s<179 then
                  9948+43*(s-177)
                else
                  10035+45*(s-179)
              else
                if s<183 then
                  10126+47*(s-181)
                else
                  if s<184 then
                    10221
                  else
                    10270+50*(s-184)
          else
            if s<194 then
              if s<190 then
                if s<188 then
                  10371+52*(s-186)
                else
                  10476+54*(s-188)
              else
                if s<192 then
                  10585+56*(s-190)
                else
                  10698+58*(s-192)
            else
              if s<198 then
                if s<196 then
                  10815+60*(s-194)
                else
                  10936+62*(s-196)
              else
                if s<200 then
                  11061+64*(s-198)
                else
                  if s<201 then
                    11190
                  else
                    11256+67*(s-201)
      else
        if s<237 then
          if s<220 then
            if s<211 then
              if s<207 then
                if s<205 then
                  11391+69*(s-203)
                else
                  11530+71*(s-205)
              else
                if s<209 then
                  11673+73*(s-207)
                else
                  11820+75*(s-209)
            else
              if s<215 then
                if s<213 then
                  11971+77*(s-211)
                else
                  12126+79*(s-213)
              else
                if s<217 then
                  12285+81*(s-215)
                else
                  if s<218 then
                    12448
                  else
                    12531+84*(s-218)
          else
            if s<228 then
              if s<224 then
                if s<222 then
                  12700+86*(s-220)
                else
                  12873+88*(s-222)
              else
                if s<226 then
                  13050+90*(s-224)
                else
                  13231+92*(s-226)
            else
              if s<232 then
                if s<230 then
                  13416+94*(s-228)
                else
                  13605+96*(s-230)
              else
                if s<234 then
                  13798+98*(s-232)
                else
                  if s<235 then
                    13995
                  else
                    14095+101*(s-235)
        else
          if s<254 then
            if s<245 then
              if s<241 then
                if s<239 then
                  14298+103*(s-237)
                else
                  14505+105*(s-239)
              else
                if s<243 then
                  14716+107*(s-241)
                else
                  14931+109*(s-243)
            else
              if s<249 then
                if s<247 then
                  15150+111*(s-245)
                else
                  15373+113*(s-247)
              else
                if s<251 then
                  15600+115*(s-249)
                else
                  if s<252 then
                    15831
                  else
                    15948+118*(s-252)
          else
            if s<262 then
              if s<258 then
                if s<256 then
                  16185+120*(s-254)
                else
                  16426+122*(s-256)
              else
                if s<260 then
                  16671+124*(s-258)
                else
                  16920+126*(s-260)
            else
              if s<266 then
                if s<264 then
                  17173+128*(s-262)
                else
                  17430+130*(s-264)
              else
                if s<268 then
                  17691+132*(s-266)
                else
                  if s<269 then
                    17956
                  else
                    18090+135*(s-269)
  else
    if s<406 then
      if s<338 then
        if s<304 then
          if s<287 then
            if s<279 then
              if s<275 then
                if s<273 then
                  18441+73*(s-271)
                else
                  18588+74*(s-273)
              else
                if s<277 then
                  18736+74*(s-275)
                else
                  18885+75*(s-277)
            else
              if s<283 then
                if s<281 then
                  19035+75*(s-279)
                else
                  19186+76*(s-281)
              else
                if s<285 then
                  19338+76*(s-283)
                else
                  19491+77*(s-285)
          else
            if s<295 then
              if s<291 then
                if s<289 then
                  19645+77*(s-287)
                else
                  19800+78*(s-289)
              else
                if s<293 then
                  19956+78*(s-291)
                else
                  20113+79*(s-293)
            else
              if s<299 then
                if s<297 then
                  20271+79*(s-295)
                else
                  20430+80*(s-297)
              else
                if s<301 then
                  20590+80*(s-299)
                else
                  20751+81*(s-301)
        else
          if s<321 then
            if s<312 then
              if s<308 then
                20994+82*(s-304)
              else
                21322+83*(s-308)
            else
              if s<316 then
                21654+84*(s-312)
              else
                21990+85*(s-316)
          else
            if s<329 then
              if s<325 then
                22416+86*(s-321)
              else
                22761+87*(s-325)
            else
              if s<333 then
                23110+88*(s-329)
              else
                if s<335 then
                  23463+89*(s-333)
                else
                  if s<336 then
                    23641
                  else
                    23730+90*(s-336)
      else
        if s<372 then
          if s<355 then
            if s<346 then
              if s<342 then
                if s<340 then
                  23910+90*(s-338)
                else
                  24090+91*(s-340)
              else
                if s<344 then
                  24272+91*(s-342)
                else
                  24454+92*(s-344)
            else
              if s<350 then
                if s<348 then
                  24638+92*(s-346)
                else
                  24822+93*(s-348)
              else
                if s<352 then
                  25008+93*(s-350)
                else
                  25194+94*(s-352)
          else
            if s<363 then
              if s<359 then
                if s<357 then
                  25476+94*(s-355)
                else
                  25665+95*(s-357)
              else
                if s<361 then
                  25855+95*(s-359)
                else
                  26046+96*(s-361)
            else
              if s<367 then
                if s<365 then
                  26238+96*(s-363)
                else
                  26431+97*(s-365)
              else
                if s<369 then
                  26625+97*(s-367)
                else
                  26820+98*(s-369)
        else
          if s<389 then
            if s<380 then
              if s<376 then
                27114+99*(s-372)
              else
                27510+100*(s-376)
            else
              if s<384 then
                27910+101*(s-380)
              else
                28314+102*(s-384)
          else
            if s<397 then
              if s<393 then
                28825+103*(s-389)
              else
                29238+104*(s-393)
            else
              if s<401 then
                29655+105*(s-397)
              else
                if s<403 then
                  30076+106*(s-401)
                else
                  if s<404 then
                    30288
                  else
                    30394+107*(s-404)
    else
      if s<474 then
        if s<440 then
          if s<423 then
            if s<414 then
              if s<410 then
                if s<408 then
                  30608+107*(s-406)
                else
                  30822+108*(s-408)
              else
                if s<412 then
                  31038+108*(s-410)
                else
                  31254+109*(s-412)
            else
              if s<418 then
                if s<416 then
                  31472+109*(s-414)
                else
                  31690+110*(s-416)
              else
                if s<420 then
                  31910+110*(s-418)
                else
                  32130+111*(s-420)
          else
            if s<431 then
              if s<427 then
                if s<425 then
                  32463+111*(s-423)
                else
                  32686+112*(s-425)
              else
                if s<429 then
                  32910+112*(s-427)
                else
                  33135+113*(s-429)
            else
              if s<435 then
                if s<433 then
                  33361+113*(s-431)
                else
                  33588+114*(s-433)
              else
                if s<437 then
                  33816+114*(s-435)
                else
                  34045+115*(s-437)
        else
          if s<457 then
            if s<448 then
              if s<444 then
                34390+116*(s-440)
              else
                34854+117*(s-444)
            else
              if s<452 then
                35322+118*(s-448)
              else
                35794+119*(s-452)
          else
            if s<465 then
              if s<461 then
                36390+120*(s-457)
              else
                36871+121*(s-461)
            else
              if s<469 then
                37356+122*(s-465)
              else
                if s<471 then
                  37845+123*(s-469)
                else
                  if s<472 then
                    38091
                  else
                    38214+124*(s-472)
      else
        if s<508 then
          if s<491 then
            if s<482 then
              if s<478 then
                if s<476 then
                  38462+124*(s-474)
                else
                  38710+125*(s-476)
              else
                if s<480 then
                  38960+125*(s-478)
                else
                  39210+126*(s-480)
            else
              if s<486 then
                if s<484 then
                  39462+126*(s-482)
                else
                  39714+127*(s-484)
              else
                if s<488 then
                  39968+127*(s-486)
                else
                  40222+128*(s-488)
          else
            if s<499 then
              if s<495 then
                if s<493 then
                  40606+128*(s-491)
                else
                  40863+129*(s-493)
              else
                if s<497 then
                  41121+129*(s-495)
                else
                  41380+130*(s-497)
            else
              if s<503 then
                if s<501 then
                  41640+130*(s-499)
                else
                  41901+131*(s-501)
              else
                if s<505 then
                  42163+131*(s-503)
                else
                  42426+132*(s-505)
        else
          if s<525 then
            if s<516 then
              if s<512 then
                42822+133*(s-508)
              else
                43354+134*(s-512)
            else
              if s<520 then
                43890+135*(s-516)
              else
                if s<522 then
                  44430+136*(s-520)
                else
                  if s<523 then
                    44702
                  else
                    44839+146*(s-523)
          else
            if s<533 then
              if s<529 then
                if s<527 then
                  45131+147*(s-525)
                else
                  45424+147*(s-527)
              else
                if s<531 then
                  45718+148*(s-529)
                else
                  46013+148*(s-531)
            else
              if s<537 then
                if s<535 then
                  46309+149*(s-533)
                else
                  46606+149*(s-535)
              else
                if s<539 then
                  46904+149*(s-537)
                else
                  47202+150*(s-539)

private theorem slice_0 :
    FiniteBooleanRows.slice 542 32 (row 68 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 542 32 (row 68 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 542 32 (row 68 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 542 32 (row 68 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 542 32 (row 68 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 542 32 (row 68 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 542 32 (row 68 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 542 32 (row 68 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 542 32 (row 68 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 542 32 (row 68 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 542 32 (row 68 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 542 32 (row 68 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 542 32 (row 68 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 542 32 (row 68 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 542 32 (row 68 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 542 32 (row 68 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 542 32 (row 68 values) 16=true := by decide +kernel

private theorem rows : (List.range (order 68+1)).all (row 68 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<17 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
  · exact slice_0
  · exact slice_1
  · exact slice_2
  · exact slice_3
  · exact slice_4
  · exact slice_5
  · exact slice_6
  · exact slice_7
  · exact slice_8
  · exact slice_9
  · exact slice_10
  · exact slice_11
  · exact slice_12
  · exact slice_13
  · exact slice_14
  · exact slice_15
  · exact slice_16

theorem profile : Nonempty (Profile 68) :=
  profile_from_rows 68 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData68

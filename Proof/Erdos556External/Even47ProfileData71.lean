module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 71. -/
namespace Erdos556External.Even47ProfileData71

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<283 then
    if s<141 then
      if s<70 then
        if s<35 then
          if s<17 then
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
                  if s<15 then
                    91
                  else
                    105+15*(s-15)
          else
            if s<26 then
              if s<21 then
                if s<19 then
                  136+17*(s-17)
                else
                  171+19*(s-19)
              else
                if s<23 then
                  210+21*(s-21)
                else
                  if s<24 then
                    253
                  else
                    276+24*(s-24)
            else
              if s<30 then
                if s<28 then
                  325+26*(s-26)
                else
                  378+28*(s-28)
              else
                if s<32 then
                  435+30*(s-30)
                else
                  if s<33 then
                    496
                  else
                    528+33*(s-33)
        else
          if s<52 then
            if s<43 then
              if s<39 then
                if s<37 then
                  595+35*(s-35)
                else
                  666+37*(s-37)
              else
                if s<41 then
                  741+39*(s-39)
                else
                  820+41*(s-41)
            else
              if s<47 then
                if s<45 then
                  903+43*(s-43)
                else
                  990+45*(s-45)
              else
                if s<49 then
                  1081+47*(s-47)
                else
                  if s<50 then
                    1176
                  else
                    1225+50*(s-50)
          else
            if s<61 then
              if s<56 then
                if s<54 then
                  1326+52*(s-52)
                else
                  1431+54*(s-54)
              else
                if s<58 then
                  1540+56*(s-56)
                else
                  if s<59 then
                    1653
                  else
                    1711+59*(s-59)
            else
              if s<65 then
                if s<63 then
                  1830+61*(s-61)
                else
                  1953+63*(s-63)
              else
                if s<67 then
                  2080+65*(s-65)
                else
                  if s<68 then
                    2211
                  else
                    2278+68*(s-68)
      else
        if s<105 then
          if s<87 then
            if s<78 then
              if s<74 then
                if s<72 then
                  2415+70*(s-70)
                else
                  2556+72*(s-72)
              else
                if s<76 then
                  2701+74*(s-74)
                else
                  2850+76*(s-76)
            else
              if s<82 then
                if s<80 then
                  3003+78*(s-78)
                else
                  3160+80*(s-80)
              else
                if s<84 then
                  3321+82*(s-82)
                else
                  if s<85 then
                    3486
                  else
                    3570+85*(s-85)
          else
            if s<96 then
              if s<91 then
                if s<89 then
                  3741+87*(s-87)
                else
                  3916+89*(s-89)
              else
                if s<93 then
                  4095+91*(s-91)
                else
                  if s<94 then
                    4278
                  else
                    4371+94*(s-94)
            else
              if s<100 then
                if s<98 then
                  4560+96*(s-96)
                else
                  4753+98*(s-98)
              else
                if s<102 then
                  4950+100*(s-100)
                else
                  if s<103 then
                    5151
                  else
                    5253+103*(s-103)
        else
          if s<123 then
            if s<114 then
              if s<109 then
                if s<107 then
                  5460+105*(s-105)
                else
                  5671+107*(s-107)
              else
                if s<111 then
                  5886+109*(s-109)
                else
                  if s<112 then
                    6105
                  else
                    6216+112*(s-112)
            else
              if s<118 then
                if s<116 then
                  6441+114*(s-114)
                else
                  6670+116*(s-116)
              else
                if s<120 then
                  6903+118*(s-118)
                else
                  if s<121 then
                    7140
                  else
                    7260+121*(s-121)
          else
            if s<132 then
              if s<127 then
                if s<125 then
                  7503+123*(s-123)
                else
                  7750+125*(s-125)
              else
                if s<129 then
                  8001+127*(s-127)
                else
                  if s<130 then
                    8256
                  else
                    8385+130*(s-130)
            else
              if s<136 then
                if s<134 then
                  8646+132*(s-132)
                else
                  8911+134*(s-134)
              else
                if s<138 then
                  9180+136*(s-136)
                else
                  if s<139 then
                    9453
                  else
                    9591+139*(s-139)
    else
      if s<212 then
        if s<176 then
          if s<158 then
            if s<149 then
              if s<145 then
                if s<143 then
                  9870+1*(s-141)
                else
                  9873+3*(s-143)
              else
                if s<147 then
                  9880+5*(s-145)
                else
                  9891+7*(s-147)
            else
              if s<153 then
                if s<151 then
                  9906+9*(s-149)
                else
                  9925+11*(s-151)
              else
                if s<155 then
                  9948+13*(s-153)
                else
                  if s<156 then
                    9975
                  else
                    9990+16*(s-156)
          else
            if s<167 then
              if s<162 then
                if s<160 then
                  10023+18*(s-158)
                else
                  10060+20*(s-160)
              else
                if s<164 then
                  10101+22*(s-162)
                else
                  if s<165 then
                    10146
                  else
                    10170+25*(s-165)
            else
              if s<171 then
                if s<169 then
                  10221+27*(s-167)
                else
                  10276+29*(s-169)
              else
                if s<173 then
                  10335+31*(s-171)
                else
                  if s<174 then
                    10398
                  else
                    10431+34*(s-174)
        else
          if s<194 then
            if s<185 then
              if s<180 then
                if s<178 then
                  10500+36*(s-176)
                else
                  10573+38*(s-178)
              else
                if s<182 then
                  10650+40*(s-180)
                else
                  if s<183 then
                    10731
                  else
                    10773+43*(s-183)
            else
              if s<189 then
                if s<187 then
                  10860+45*(s-185)
                else
                  10951+47*(s-187)
              else
                if s<191 then
                  11046+49*(s-189)
                else
                  if s<192 then
                    11145
                  else
                    11196+52*(s-192)
          else
            if s<203 then
              if s<198 then
                if s<196 then
                  11301+54*(s-194)
                else
                  11410+56*(s-196)
              else
                if s<200 then
                  11523+58*(s-198)
                else
                  if s<201 then
                    11640
                  else
                    11700+61*(s-201)
            else
              if s<207 then
                if s<205 then
                  11823+63*(s-203)
                else
                  11950+65*(s-205)
              else
                if s<209 then
                  12081+67*(s-207)
                else
                  if s<210 then
                    12216
                  else
                    12285+70*(s-210)
      else
        if s<247 then
          if s<229 then
            if s<220 then
              if s<216 then
                if s<214 then
                  12426+72*(s-212)
                else
                  12571+74*(s-214)
              else
                if s<218 then
                  12720+76*(s-216)
                else
                  12873+78*(s-218)
            else
              if s<224 then
                if s<222 then
                  13030+80*(s-220)
                else
                  13191+82*(s-222)
              else
                if s<226 then
                  13356+84*(s-224)
                else
                  if s<227 then
                    13525
                  else
                    13611+87*(s-227)
          else
            if s<238 then
              if s<233 then
                if s<231 then
                  13786+89*(s-229)
                else
                  13965+91*(s-231)
              else
                if s<235 then
                  14148+93*(s-233)
                else
                  if s<236 then
                    14335
                  else
                    14430+96*(s-236)
            else
              if s<242 then
                if s<240 then
                  14623+98*(s-238)
                else
                  14820+100*(s-240)
              else
                if s<244 then
                  15021+102*(s-242)
                else
                  if s<245 then
                    15226
                  else
                    15330+105*(s-245)
        else
          if s<265 then
            if s<256 then
              if s<251 then
                if s<249 then
                  15541+107*(s-247)
                else
                  15756+109*(s-249)
              else
                if s<253 then
                  15975+111*(s-251)
                else
                  if s<254 then
                    16198
                  else
                    16311+114*(s-254)
            else
              if s<260 then
                if s<258 then
                  16540+116*(s-256)
                else
                  16773+118*(s-258)
              else
                if s<262 then
                  17010+120*(s-260)
                else
                  if s<263 then
                    17251
                  else
                    17373+123*(s-263)
          else
            if s<274 then
              if s<269 then
                if s<267 then
                  17620+125*(s-265)
                else
                  17871+127*(s-267)
              else
                if s<271 then
                  18126+129*(s-269)
                else
                  if s<272 then
                    18385
                  else
                    18516+132*(s-272)
            else
              if s<278 then
                if s<276 then
                  18781+134*(s-274)
                else
                  19050+136*(s-276)
              else
                if s<280 then
                  19323+138*(s-278)
                else
                  if s<281 then
                    19600
                  else
                    19740+141*(s-281)
  else
    if s<424 then
      if s<353 then
        if s<318 then
          if s<300 then
            if s<291 then
              if s<287 then
                if s<285 then
                  20091+76*(s-283)
                else
                  20244+77*(s-285)
              else
                if s<289 then
                  20398+77*(s-287)
                else
                  20553+78*(s-289)
            else
              if s<295 then
                if s<293 then
                  20709+78*(s-291)
                else
                  20866+79*(s-293)
              else
                if s<297 then
                  21024+79*(s-295)
                else
                  21183+80*(s-297)
          else
            if s<309 then
              if s<304 then
                21423+81*(s-300)
              else
                21747+82*(s-304)
            else
              if s<313 then
                22158+83*(s-309)
              else
                if s<315 then
                  22491+84*(s-313)
                else
                  if s<316 then
                    22659
                  else
                    22743+85*(s-316)
        else
          if s<335 then
            if s<326 then
              if s<322 then
                if s<320 then
                  22913+85*(s-318)
                else
                  23083+86*(s-320)
              else
                if s<324 then
                  23255+86*(s-322)
                else
                  23427+87*(s-324)
            else
              if s<330 then
                if s<328 then
                  23601+87*(s-326)
                else
                  23775+88*(s-328)
              else
                if s<332 then
                  23951+88*(s-330)
                else
                  24127+89*(s-332)
          else
            if s<344 then
              if s<339 then
                if s<337 then
                  24394+89*(s-335)
                else
                  24573+90*(s-337)
              else
                if s<341 then
                  24753+90*(s-339)
                else
                  24934+91*(s-341)
            else
              if s<348 then
                25207+92*(s-344)
              else
                25575+93*(s-348)
      else
        if s<388 then
          if s<370 then
            if s<361 then
              if s<357 then
                26041+94*(s-353)
              else
                26418+95*(s-357)
            else
              if s<365 then
                26799+96*(s-361)
              else
                if s<367 then
                  27184+97*(s-365)
                else
                  if s<368 then
                    27378
                  else
                    27475+98*(s-368)
          else
            if s<379 then
              if s<374 then
                if s<372 then
                  27671+98*(s-370)
                else
                  27867+99*(s-372)
              else
                if s<376 then
                  28065+99*(s-374)
                else
                  28263+100*(s-376)
            else
              if s<383 then
                if s<381 then
                  28563+100*(s-379)
                else
                  28764+101*(s-381)
              else
                if s<385 then
                  28966+101*(s-383)
                else
                  29169+102*(s-385)
        else
          if s<406 then
            if s<397 then
              if s<392 then
                29475+103*(s-388)
              else
                29887+104*(s-392)
            else
              if s<401 then
                30408+105*(s-397)
              else
                if s<403 then
                  30829+106*(s-401)
                else
                  if s<404 then
                    31041
                  else
                    31147+107*(s-404)
          else
            if s<415 then
              if s<410 then
                if s<408 then
                  31361+107*(s-406)
                else
                  31575+108*(s-408)
              else
                if s<412 then
                  31791+108*(s-410)
                else
                  32007+109*(s-412)
            else
              if s<419 then
                if s<417 then
                  32334+109*(s-415)
                else
                  32553+110*(s-417)
              else
                if s<421 then
                  32773+110*(s-419)
                else
                  32994+111*(s-421)
    else
      if s<495 then
        if s<459 then
          if s<441 then
            if s<432 then
              if s<428 then
                33327+112*(s-424)
              else
                33775+113*(s-428)
            else
              if s<436 then
                34227+114*(s-432)
              else
                34683+115*(s-436)
          else
            if s<450 then
              if s<445 then
                35259+116*(s-441)
              else
                if s<447 then
                  35724+117*(s-445)
                else
                  if s<448 then
                    35958
                  else
                    36075+118*(s-448)
            else
              if s<454 then
                if s<452 then
                  36311+118*(s-450)
                else
                  36547+119*(s-452)
              else
                if s<456 then
                  36785+119*(s-454)
                else
                  37023+120*(s-456)
        else
          if s<477 then
            if s<468 then
              if s<463 then
                if s<461 then
                  37383+120*(s-459)
                else
                  37624+121*(s-461)
              else
                if s<465 then
                  37866+121*(s-463)
                else
                  38109+122*(s-465)
            else
              if s<472 then
                38475+123*(s-468)
              else
                38967+124*(s-472)
          else
            if s<486 then
              if s<481 then
                39588+125*(s-477)
              else
                if s<483 then
                  40089+126*(s-481)
                else
                  if s<484 then
                    40341
                  else
                    40467+127*(s-484)
            else
              if s<490 then
                if s<488 then
                  40721+127*(s-486)
                else
                  40975+128*(s-488)
              else
                if s<492 then
                  41231+128*(s-490)
                else
                  41487+129*(s-492)
      else
        if s<530 then
          if s<512 then
            if s<503 then
              if s<499 then
                if s<497 then
                  41874+129*(s-495)
                else
                  42133+130*(s-497)
              else
                if s<501 then
                  42393+130*(s-499)
                else
                  42654+131*(s-501)
            else
              if s<507 then
                if s<505 then
                  42916+131*(s-503)
                else
                  43179+132*(s-505)
              else
                if s<509 then
                  43443+132*(s-507)
                else
                  43708+133*(s-509)
          else
            if s<521 then
              if s<516 then
                44107+134*(s-512)
              else
                44643+135*(s-516)
            else
              if s<525 then
                45319+136*(s-521)
              else
                if s<527 then
                  45864+137*(s-525)
                else
                  if s<528 then
                    46138
                  else
                    46275+138*(s-528)
        else
          if s<548 then
            if s<539 then
              if s<534 then
                if s<532 then
                  46551+138*(s-530)
                else
                  46827+139*(s-532)
              else
                if s<536 then
                  47105+139*(s-534)
                else
                  if s<537 then
                    47383
                  else
                    47523+144*(s-537)
            else
              if s<543 then
                47817+151*(s-539)
              else
                48422+152*(s-543)
          else
            if s<557 then
              if s<552 then
                49183+153*(s-548)
              else
                if s<554 then
                  49796+153*(s-552)
                else
                  if s<555 then
                    50103
                  else
                    50258+154*(s-555)
            else
              if s<561 then
                50567+155*(s-557)
              else
                if s<563 then
                  51188+156*(s-561)
                else
                  if s<564 then
                    51500
                  else
                    51656+157*(s-564)

private theorem slice_0 :
    FiniteBooleanRows.slice 566 32 (row 71 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 566 32 (row 71 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 566 32 (row 71 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 566 32 (row 71 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 566 32 (row 71 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 566 32 (row 71 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 566 32 (row 71 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 566 32 (row 71 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 566 32 (row 71 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 566 32 (row 71 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 566 32 (row 71 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 566 32 (row 71 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 566 32 (row 71 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 566 32 (row 71 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 566 32 (row 71 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 566 32 (row 71 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 566 32 (row 71 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 566 32 (row 71 values) 17=true := by decide +kernel

private theorem rows : (List.range (order 71+1)).all (row 71 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<18 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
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
  · exact slice_17

theorem profile : Nonempty (Profile 71) :=
  profile_from_rows 71 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData71

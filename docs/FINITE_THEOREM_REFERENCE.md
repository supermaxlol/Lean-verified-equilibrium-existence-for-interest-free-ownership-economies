# Finite theorem guide

## Sources and scope

- This guide uses two files at commit `c59e913a`. (Tight:21-25)
- `Tight` means `formal/CompleteLoopVoteTight.lean`. (Tight:21-25)
- `Hours` means `formal/CompleteLoopVoteTreeHours.lean`. (Hours:18-29)
- The guide explains `votes_tight` and `hours_votes_tight`. (Tight:21-25)
- Both results are labelled **PROVED** in the header. (Tight:21-25)
- The header claims existence on every finite tree of shocks. (Tight:21-24)
- The header does not claim an infinite tree result. (Tight:57-58)

## What the tight file joins

- The milestone chain has votes on every finite tree. (Tight:12-14)
- Compute capacity wears out there. (Tight:12-14)
- Compute capacity is paid for out of the rent. (Tight:12-14)
- The repair ledger accounts for the levy. (Tight:12-14)
- This file joins the chain and the ledger. (Tight:12-14)
- A levy above institutional need is closed. (Tight:15-17)
- A compute price above cost is closed. (Tight:15-17)
- Output paid to nobody is closed. (Tight:15-17)
- All three are closed in one economy. (Tight:15-17)

## `votes_tight`: assumed

### Base assumptions

- The household type `I` is nonempty. (Tight:336-337)
- The data are `D : VData I κ J`. (Tight:336-337)
- The levy bound is `lbar`. (Tight:336-337)
- The administration share is `u`. (Tight:336-337)
- The base assumption is `b : VoteBase D lbar`. (Tight:336-337)
- The share satisfies `0 ≤ u`. (Tight:336-337)
- `VoteBase` covers technology. (Tight:327-330)
- `VoteBase` covers patience. (Tight:327-330)
- `VoteBase` covers labour. (Tight:327-330)
- `VoteBase` covers compute capacity that wears out. (Tight:327-330)
- Capacity costs `bc` a unit. (Tight:327-330)
- `VoteBase` covers the voting rule. (Tight:327-330)

### Tree assumptions

- The shock type `St` is finite. (Tight:339-340)
- The shock map is `e : St → Disturbance`. (Tight:339-340)
- The initial institution state is `x0`. (Tight:339-340)
- The law is `P : List St → St → ℝ`. (Tight:339-340)
- The length is `T : ℕ`. (Tight:339-340)
- The reachable histories form a finite type. (Tight:339-340)
- Equality on reachable histories is decidable. (Tight:339-340)
- The initial state is institutionally viable. (Tight:341-343)
- Its budget is at most `adminCost x0`. (Tight:341-343)
- No shock is `Disturbance.costSurge`. (Tight:341-343)
- Every probability `P h s` is nonnegative. (Tight:341-343)
- Every row of `P` sums to one. (Tight:341-343)
- The bound `2 * adminCost x0 * u ≤ lbar` holds. (Tight:341-343)

### The levy rule used

- The economy is `tightV e x0 P T D u c`. (Tight:242-244)
- Its levy rule is `lastFree T (tightRule x0)`. (Tight:242-244)
- Its capacity floor is the constant `c`. (Tight:242-244)
- The levy is one administration while financing is open. (Tight:21-24)
- The levy is two administrations after a failure. (Tight:21-24)
- There is no levy at the last date. (Tight:327-332)
- The levy costs at most `lbar` of output. (Tight:327-332)
- `lastFree` uses `f` before date `T`. (Tight:90-92)
- `lastFree` gives zero at date `T` and later. (Tight:90-92)
- A levy at `T` would buy later administration. (Tight:90-92)
- That later date does not come. (Tight:90-92)
- The levy at a date `T` history is zero. (Tight:112-113)

## `votes_tight`: proved

### Bounds chosen first

- There are numbers `m0`, `M`, and `c`. (Tight:336-338)
- The capital floor satisfies `0 < m0`. (Tight:336-338)
- The floor satisfies `m0 ≤ D.P.K0`. (Tight:336-338)
- The top satisfies `D.P.K0 ≤ M`. (Tight:336-338)
- The capacity floor satisfies `0 < c`. (Tight:336-338)
- One capital floor serves every law. (Tight:327-335)
- One capital top serves every law. (Tight:327-335)
- One capacity floor serves every law. (Tight:327-335)
- The same bounds serve every length. (Tight:327-335)

### Equilibrium on each tree

- There is a plan `z`. (Tight:341-345)
- There are claims `a`. (Tight:341-345)
- The pair satisfies `TightVotes e x0 P T D u c z a`. (Tight:341-345)
- Capital `z n 0` is at least `m0` at non-last nodes. (Tight:341-345)
- Capital `z n 0` is at most `M` at non-last nodes. (Tight:341-345)
- A non-last node here has a child node. (Tight:341-345)
- The households vote on who pays the levy. (Tight:21-24)
- The households vote on new compute capacity. (Tight:21-24)
- The institution stock never exceeds one administration. (Tight:21-24)
- Goods balance with nothing left over. (Tight:327-335)

### The five parts of `TightVotes`

- `eq` is `VoteEq` for the tight economy. (Tight:246-251)
- It means best plans against the risk. (Tight:246-251)
- It means claims add up. (Tight:246-251)
- It means no ballot is beaten. (Tight:246-251)
- `chain` is `FullChainAt` at every node. (Tight:252-254)
- The milestone chain holds at every node. (Tight:327-335)
- `stock` fixes the institution stock at every node. (Tight:255-261)
- The stock is `adminCost x0` while financing is open. (Tight:255-261)
- The stock is zero after a failure. (Tight:255-261)
- `split` is `VoteSplit` for every parent and child. (Tight:262-265)
- It holds whichever node comes next. (Tight:262-265)
- `last` covers every node. (Tight:266-267)
- Each node has a next node or settles last. (Tight:266-267)

## Each use of output by name

### Settlement before a next date

- `VoteSplit` is settlement at node `m`. (Tight:124-129)
- Node `n` comes next after `m`. (Tight:124-129)
- Some shock `s` gives the child history. (Tight:130-133)
- The child history is `s :: hl m`. (Tight:130-133)
- Administration units use their cost at `m`. (Tight:124-129)

The uses are these seven terms. (Tight:26-30)

- Households use `∑ j, eats V z a j m`. (Tight:130-135)
- Capital carried out is `z m 0`. (Tight:130-135)
- Investment in capacity is `iN V plain z m`. (Tight:130-135)
- Compute running cost is `V.prod.uc * min (V.prod.D (kN V plain z m)) (cap V z m)`. (Tight:130-136)
- Administration paid is `paidAdmin ... * (u * yN V plain z m)`. (Tight:130-137)
- Stock carried on is `(stateAt ... (hl n)).budget * (u * yN V plain z m)`. (Tight:130-138)
- What the cut destroyed is `cutLoss ... * (u * yN V plain z m)`. (Tight:130-139)
- The administration term is paid at `n`. (Tight:124-129)
- The stock term is carried on to `n`. (Tight:124-129)
- The cut term is what the shock destroyed. (Tight:124-129)

The sources are these three terms. (Tight:26-30)

- Output is `yN V plain z m`. (Tight:139-140)
- Capital left is `(1 - V.P.δ) * kN V plain z m`. (Tight:139-140)
- Stock brought in is `(stateAt ... (hl m)).budget * (u * yN V plain z m)`. (Tight:139-140)
- The seven uses equal the three sources. (Tight:130-140)
- No term is left over. (Tight:26-30)
- `vote_split` proves this split at every node. (Tight:153-157)
- It holds for any finite tree. (Tight:153-157)
- It holds whichever child comes next. (Tight:153-157)

### Settlement at the last date

- `LastAt` is settlement at a last date. (Tight:142-144)
- Every household carries out zero claims. (Tight:144-147)
- Capital carried out `z m 0` is zero. (Tight:144-147)
- Investment `iN V plain z m` is zero. (Tight:144-147)
- The levy share `V.lam m` is zero. (Tight:144-147)
- Household use plus compute running cost is everything. (Tight:31-34)
- Their sum equals output plus capital left. (Tight:144-147)
- Nothing is carried out at the last date. (Tight:31-34)
- Nothing is invested at the last date. (Tight:31-34)
- `vote_last` proves last date settlement. (Tight:197-201)
- `last_carries_none` proves no claims are carried out. (Tight:165-170)
- A household could consume carried claims. (Tight:165-170)

### Dropping one account

- `drop_one_NEGATIVE` is the negative result. (Tight:49-53)
- It assumes a regular market `MktReg V.prod`. (Tight:210-215)
- It assumes settlement `VoteAt V z a n`. (Tight:210-215)
- It assumes a positive levy share at `n`. (Tight:210-215)
- It assumes a positive total cost of work. (Tight:210-215)
- Dropping levy uses leaves output not used up. (Tight:210-213)
- Dropping compute costs leaves output not used up. (Tight:210-213)
- Dropping work cost leaves output not used up. (Tight:210-213)
- The first strict inequality drops the levy term. (Tight:214-218)
- The second strict inequality drops compute terms. (Tight:219-220)
- The third uses consumption without work cost. (Tight:221-223)
- Pile-up levies are in the repair ledger file. (Tight:49-53)

## `hours_votes_tight`: assumed

### Base assumptions

- The household type `I` is nonempty. (Tight:356-358)
- Equality on `J` is decidable. (Tight:356-358)
- The hours economy is `G`. (Tight:356-358)
- Initial claims are `x`. (Tight:356-358)
- The parameters are `dc`, `bc`, `tlo`, and `thi`. (Tight:356-358)
- The levy bound and share are `lbar` and `u`. (Tight:356-358)
- The voting rule is `r`. (Tight:356-358)
- The base assumption is `HoursBase G x dc bc tlo thi r lbar`. (Tight:356-358)
- The share satisfies `0 ≤ u`. (Tight:356-358)
- `HoursBase` covers technology. (Hours:80-82)
- `HoursBase` covers patience. (Hours:80-82)
- `HoursBase` covers efficiency. (Hours:80-82)
- `HoursBase` covers the levy bound. (Hours:80-82)
- `HoursBase` covers capacity. (Hours:80-82)
- `HoursBase` covers the voting rule. (Hours:80-82)

### Every `HoursBase` field

- `hreg` is `HReg G`. (Hours:85)
- Every discount factor satisfies `G.P.β j < 1`. (Hours:86)
- Every curvature satisfies `1 < G.σ j`. (Hours:87)
- Every efficiency satisfies `0 < G.e j`. (Hours:88)
- Depreciation satisfies `0 < G.P.δ`. (Hours:89)
- Depreciation satisfies `G.P.δ < 1`. (Hours:90)
- The levy bound satisfies `0 ≤ lbar`. (Hours:91)
- The lower split satisfies `0 ≤ tlo`. (Hours:92)
- The split bounds satisfy `tlo ≤ thi`. (Hours:93)
- The upper split satisfies `thi ≤ 1`. (Hours:94)
- The capital condition is `thi * lbar < G.P.α`. (Hours:95)
- The wage condition is `(1 - tlo) * lbar < (1 - G.P.α - G.P.γ) / (1 + G.ψ)`. (Hours:96)
- Labour's largest levy part stays below net pay. (Hours:80-82)
- Net pay is pay net of work cost. (Hours:80-82)
- Every initial claim is nonnegative. (Hours:97)
- Initial claims sum to one. (Hours:98)
- Capacity depreciation satisfies `0 ≤ dc`. (Hours:99)
- Capacity depreciation satisfies `dc < 1`. (Hours:100)
- Capacity cost satisfies `0 < bc`. (Hours:101)
- The quota satisfies `1 / 2 ≤ r.quota`. (Hours:102)
- Every voting weight is continuous in claims. (Hours:103)

### How hours enter the voting data

- The voting data are `hoursD G x dc bc tlo thi r`. (Tight:365-368)
- Production is output at the cleared labour market. (Hours:63-65)
- Work cost is each household's own chosen-hours cost. (Hours:63-65)
- The price and technology data come from `G.P`. (Hours:66-68)
- Initial claims are `x`. (Hours:66-70)
- Curvature comes from `G.σ`. (Hours:66-71)
- Labour shares are `ell G`. (Hours:66-72)
- Production is `hoursMkt G`. (Hours:66-73)
- Work cost uses `cost G.ψ (G.χ j)`. (Hours:66-74)
- Chosen hours there are `hM G K C 0 j`. (Hours:66-74)
- The fields `dc` and `bc` pass through. (Hours:66-76)
- The fields `tlo` and `thi` pass through. (Hours:66-78)
- The voting rule is `r`. (Hours:66-79)
- `hours_base` turns `HoursBase` into `VoteBase`. (Hours:108-111)
- Chosen hours meet every vote condition. (Hours:18-20)
- Unpaid output equals households' work costs. (Hours:18-20)
- That equality uses labour market clearing. (Hours:18-20)

### Tree assumptions

- The shock type `St` is finite. (Tight:360-361)
- The shock map is `e`. (Tight:360-361)
- The initial institution state is `x0`. (Tight:360-361)
- The law is `P`. (Tight:360-361)
- The length is `T`. (Tight:360-361)
- Reachable histories form a finite type. (Tight:360-361)
- Equality on reachable histories is decidable. (Tight:360-361)
- The initial state is institutionally viable. (Tight:362-364)
- Its budget is at most `adminCost x0`. (Tight:362-364)
- No shock is a cost surge. (Tight:362-364)
- Every probability is nonnegative. (Tight:362-364)
- Every probability row sums to one. (Tight:362-364)
- The bound `2 * adminCost x0 * u ≤ lbar` holds. (Tight:362-364)

## `hours_votes_tight`: proved

- Households also choose how long to work. (Tight:352-355)
- There are numbers `m0`, `M`, and `c`. (Tight:359-360)
- The capital floor satisfies `0 < m0`. (Tight:359-360)
- The floor satisfies `m0 ≤ G.P.K0`. (Tight:359-360)
- The top satisfies `G.P.K0 ≤ M`. (Tight:359-360)
- The capacity floor satisfies `0 < c`. (Tight:359-360)
- There is a plan `z` on each tree. (Tight:365-368)
- There are claims `a` on each tree. (Tight:365-368)
- The pair satisfies `TightVotes` with `hoursD`. (Tight:365-366)
- Capital stays between `m0` and `M` at non-last nodes. (Tight:365-367)
- Every node satisfies `HoursAt`. (Tight:365-368)
- The whole plan satisfies `HoursBest`. (Tight:365-368)
- The labour market clears at every node. (Tight:352-355)
- No better consumption, hours, and claims plan exists. (Tight:352-355)
- Household use contains its own work cost. (Tight:352-355)

### What `HoursAt` says

- The labour market clears at node capital. (Hours:155-157)
- The labour market clears at node capacity. (Hours:155-157)
- Hours are each household's one best choice. (Hours:155-157)
- Output is that market's output. (Hours:155-157)
- Rent is that market's rent. (Hours:155-157)
- Every budget holds in goods. (Hours:155-157)
- Every budget holds in hours. (Hours:155-157)
- Every budget holds in claims. (Hours:155-157)
- The market field is `MarketProps G (kN V plain z n) (cap V z n) 0`. (Hours:160)
- Node output equals `YM` at node capital and capacity. (Hours:158-163)
- Node rent equals `rentM` at node capital and capacity. (Hours:158-163)
- The budget adds use and carried claims. (Hours:158-166)
- It equals claim income plus wage income. (Hours:158-166)
- It subtracts the household head charge. (Hours:158-166)
- The head charge is its labour share of labour's levy part. (Hours:151-153)

### What `HoursBest` says

- No consumption, hours, and claims plan does better. (Hours:167-170)
- Alternative claims must meet the limits. (Hours:167-173)
- Alternative hours are nonnegative at every node. (Hours:167-173)
- Net consumption must be positive at every node. (Hours:167-175)
- Net consumption subtracts work cost. (Hours:171-175)
- Net consumption subtracts carried claims. (Hours:171-175)
- Alternative expected utility is at most plan utility. (Hours:167-179)
- `hours_best` proves this best-plan property. (Hours:212-215)
- `hours_node` proves the node property. (Hours:181-183)

## Which way the levy vote goes

- `root_split` covers the first date. (Tight:35-37)
- A household with most claims decides. (Tight:35-37)
- Votes go by claims. (Tight:400-402)
- The deciding household holds over half the claims. (Tight:403-407)
- If claim share exceeds labour share, labour pays. (Tight:35-37)
- If claim share is below labour share, capital pays. (Tight:35-37)
- The labour case gives split `z n 2 = V.tlo`. (Tight:403-407)
- The capital case gives split `z n 2 = V.thi`. (Tight:403-407)
- It assumes curvature above one. (Tight:403-406)
- It assumes positive discounted node weights. (Tight:403-406)
- It assumes the majority rule. (Tight:403-406)
- It assumes a regular market. (Tight:403-406)
- It assumes a vote equilibrium and settlement. (Tight:403-406)
- It assumes the node is first. (Tight:403-406)
- It assumes positive initial capital. (Tight:403-406)
- It assumes a positive levy share. (Tight:403-406)
- Initial claim shares sum to one. (Tight:403-407)

## Examples

### Yearly votes example

- `year_votes` uses yearly numbers. (Tight:476-479)
- A cut has chance `1/4`. (Tight:476-479)
- Votes are by claims. (Tight:476-479)
- Trees of every length are covered. (Tight:476-479)
- The length satisfies `1 ≤ T`. (Tight:480-484)
- The administration share is `1 / 10000`. (Tight:480-485)
- The levy bound in the base is `1 / 50`. (Tight:480-482)
- The rule is the majority rule. (Tight:480-482)
- Household zero holds over half the claims. (Tight:480-482)
- The result gives `TightVotes` on each tree. (Tight:480-485)
- Some node has financing closed. (Tight:480-487)
- A cut closes financing. (Tight:476-479)
- The first household decides who pays first. (Tight:476-479)
- The root split follows claim and labour shares. (Tight:480-488)

### Owners example

- `owners_witness` is labelled **PROVED**. (Tight:507-512)
- Compute is scarce at the first date. (Tight:41-43)
- Capacity falls to the next date. (Tight:41-43)
- A cut closes financing. (Tight:41-43)
- The owner of all claims decides. (Tight:41-43)
- It votes the whole levy onto labour. (Tight:41-43)
- The levy is 1% of output. (Tight:507-512)
- The levy is 2% after a failure. (Tight:507-512)
- Household zero holds all claims. (Tight:507-510)
- Household zero has half the labour. (Tight:507-510)
- Labour pays the whole first levy. (Tight:507-512)
- Compute earns a rent at the first date. (Tight:507-512)
- Initial capital is `64`. (Tight:513-516)
- The bounds bracket `64`. (Tight:513-516)
- The first split is `z n 2 = 0`. (Tight:519-522)
- First rent is positive. (Tight:519-522)
- Child capacity is below first capacity. (Tight:519-522)

### Workers example

- `workers_witness` is labelled **PROVED**. (Tight:532-534)
- The deciding household has more labour than claims. (Tight:44-45)
- It votes the whole levy onto capital. (Tight:44-45)
- Household zero has three quarters of claims. (Tight:461-464)
- Household zero has nine tenths of labour. (Tight:461-464)
- The other household has one quarter of claims. (Tight:461-464)
- The other household has one tenth of labour. (Tight:461-464)
- Capital pays the whole first levy. (Tight:532-534)
- The first split is `z n 2 = 1`. (Tight:535-537)
- Trees of length at least one are covered. (Tight:535-537)

### Chosen hours accounts example

- `hours_accounts_witness` is labelled **PROVED**. (Tight:544-547)
- It uses the yearly economy with chosen hours. (Tight:544-547)
- Initial claims are `![1, 0]`. (Tight:548-551)
- Capacity depreciation is `1 / 5`. (Tight:548-551)
- Capacity cost is `100`. (Tight:548-551)
- The split bounds are `0` and `1`. (Tight:548-551)
- The rule is the majority rule. (Tight:548-551)
- The administration share is `1 / 10000`. (Tight:548-552)
- The result gives `TightVotes`. (Tight:548-552)
- Every node satisfies `HoursAt`. (Tight:552-555)
- The levy term is positive at non-last nodes. (Tight:46-47)
- Compute cost is positive at non-last nodes. (Tight:46-47)
- Work cost is positive at non-last nodes. (Tight:46-47)
- None of the three accounts can be dropped. (Tight:544-547)

### Hours file witness

- `hours_votes_witness` is labelled **PROVED**. (Hours:28-29)
- It uses yearly numbers. (Hours:306-310)
- Votes are by claims. (Hours:306-310)
- A budget cut has chance `1/4` a year. (Hours:306-310)
- The levy reacts. (Hours:306-310)
- Trees of every length are covered. (Hours:306-310)
- The chain holds at every node. (Hours:306-310)
- The labour market clears at every node. (Hours:306-310)
- No better consumption, hours, and claims plan exists. (Hours:306-310)
- One household is twice as efficient. (Hours:28-29)
- That household works twice as long. (Hours:28-29)
- First household hours are positive. (Hours:311-320)
- Second household hours equal twice first hours. (Hours:311-320)
- Initial claims are `![1, 0]`. (Hours:311-316)
- The levy rule there is `raiseRule 150 200`. (Hours:311-319)

## Every header limit

### Tight header limits

- The tree is finite. (Tight:57-58)
- The institution still holds stock at the last date. (Tight:57-58)
- Capacity is still there at the last date. (Tight:57-58)
- Neither stock nor capacity can be consumed. (Tight:57-58)
- A surge in costs is left out. (Tight:59-60)
- That exclusion matches the repair ledger. (Tight:59-60)
- What a cut destroys is a real loss. (Tight:60-61)
- That loss has its own term. (Tight:60-61)
- The levy's size is a rule. (Tight:61-63)
- The levy's size is not a vote. (Tight:61-63)
- Votes cover who pays the levy. (Tight:61-63)
- Votes cover investment. (Tight:61-63)
- Unit administration cost `u` is given. (Tight:61-63)
- `u` is a share of output. (Tight:61-63)
- The investment vote direction is not shown. (Tight:64-65)
- No capacity share beats the share in force. (Tight:64-65)
- The witnesses do not compute that direction. (Tight:64-65)
- Other limits come from `CompleteLoopVoteTreeRange`. (Tight:66-67)
- Other limits come from `CompleteLoopVoteTreeHours`. (Tight:66-67)
- Curvature is above one. (Tight:66-68)
- Every household has some labour. (Tight:66-68)
- Wealth does not change hours. (Tight:66-69)
- Uniqueness is not claimed. (Tight:66-69)
- The numbers are an example. (Tight:66-69)
- The numbers are not fitted to data. (Tight:66-69)

### Hours header limits

- Hours respond to capital at a node. (Hours:33-34)
- Hours respond to capacity at a node. (Hours:33-34)
- Hours respond to voted investment. (Hours:33-34)
- Hours do not respond to the levy. (Hours:33-35)
- Hours do not respond to its voted split. (Hours:33-35)
- Labour's levy part is a head charge. (Hours:33-36)
- It is owed by labour share. (Hours:33-36)
- It is owed whatever hours are worked. (Hours:33-36)
- A levy collected on hours is **OPEN** on the tree. (Hours:36-37)
- There output moves with the split. (Hours:36-37)
- Wealth does not change hours. (Hours:41-42)
- Every household has efficiency above zero. (Hours:42-43)
- A household that never works is not covered. (Hours:42-43)
- The tree is finite. (Hours:44-45)
- In the Hours header, the levy counts as used up. (Hours:44-45)

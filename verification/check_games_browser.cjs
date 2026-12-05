// Serve docs/ and run: node verification/check_games_browser.cjs http://127.0.0.1:8174/
// Requires Playwright and Chromium. Set PLAYWRIGHT_CHANNEL=chrome for installed Chrome.
const assert = require('node:assert/strict');
const { chromium } = require('playwright');

const base = new URL(process.argv[2]);
const button = (scope, name) => scope.getByRole('button', { name, exact: true });
const board = page => page.locator('.game-content:visible');
const status = page => board(page).getByRole('status');
const titles = { predecessor: 'Find the previous row', cancellation: 'Cancel the sum', pareto: 'Choose the trade-off' };
const rotate = (word, n) => word.slice(n) + word.slice(0, n);

async function noOverflow(page) {
  const problems = await page.evaluate(() => {
    const right = document.documentElement.clientWidth;
    const issues = [];
    if (document.documentElement.scrollWidth > right + 1) issues.push('page');
    const panel = document.querySelector('[role="tabpanel"]:not([hidden])');
    for (const el of panel.querySelectorAll('button, a, input, fieldset, p, .game-choice, .game-cells')) {
      const rect = el.getBoundingClientRect();
      if (!rect.width || !rect.height) continue;
      if (rect.left < -1 || rect.right > right + 1 || el.scrollWidth > el.clientWidth + 2) {
        issues.push(el.innerText || el.tagName);
      }
    }
    return issues;
  });
  assert.deepEqual(problems, [], 'Horizontal overflow at ' + page.url());
}

async function goToGame(page, game) {
  const all = page.getByRole('link', { name: '← All research games', exact: true });
  if (await all.isVisible()) await all.click();
  await page.locator('a[href="#games/' + game + '"]').click();
  await page.getByRole('heading', { name: titles[game], exact: true }).waitFor();
  assert.equal(new URL(page.url()).hash, '#games/' + game);
  await noOverflow(page);
}

async function navigation(page) {
  await page.goto(new URL('#games/predecessor', base).href);
  const gamesTab = page.getByRole('tab', { name: 'Research games' });
  await gamesTab.waitFor();
  assert.equal(await gamesTab.getAttribute('aria-selected'), 'true');
  await page.keyboard.press('Tab');
  assert.equal(await page.locator(':focus').innerText(), 'Skip to content');
  await page.keyboard.press('Enter');
  assert.equal(await page.locator(':focus').getAttribute('role'), 'tabpanel');
  assert.equal(new URL(page.url()).hash, '#games/predecessor');

  // A trip to the Pareto plot and Back must restore the puzzle and its row.
  await button(board(page), 'Site 2').click();
  await gamesTab.focus();
  await page.keyboard.press('ArrowLeft');
  assert.equal(await page.locator(':focus').innerText(), 'Pareto view');
  assert.equal(new URL(page.url()).hash, '#pareto');
  await page.goBack();
  await board(page).getByRole('img', {name: 'Updated row 011'}).waitFor();

  await page.getByRole('link', {name:'← All research games', exact:true}).click();
  await page.locator('a[href="#games/pareto"]').waitFor();
  assert.equal(await page.locator(':focus').evaluate(el => el.tagName), 'H2');
  await goToGame(page, 'cancellation');
  await page.goBack();
  await page.locator('a[href="#games/pareto"]').waitFor();
  assert.equal(new URL(page.url()).hash, '#games');

  // Reopen with a fresh document for the independent puzzle answers below.
  await page.reload();
  await gamesTab.waitFor();
}

async function evidenceNavigation(page) {
  const timed = '9cc9c731636c9a45';
  const untimed = 'b758f23b48462dc0';
  const explorerHash = id => '#explorer?design=' + id;
  const timedRoute = explorerHash(timed);
  const firstRoundRoute = '#pareto?cohort=first&design=' + timed + '&resources=all&frontier=0';
  const compareRoute = '#pareto?cohort=permanent&design=l3&resources=xy&frontier=1';
  const locator = name => page.locator('#lkwo-' + name);
  const fragment = () => new URL(page.url()).hash;

  await page.goto('about:blank');
  await page.goto(new URL(timedRoute, base).href);
  await locator('grid-status').getByText('Timed in the first 32-design round').waitFor();
  assert.equal(await locator('grid-identity').innerText(), timed);
  assert.equal(await locator('explorer-link').getAttribute('href'), timedRoute);
  assert.match(await locator('grid-metrics').innerText(), /1\.568322 ms[\s\S]*69,360 KiB/);

  await locator('param-width').selectOption('16');
  await locator('grid-status').getByText('Finite checks only').waitFor();
  assert.equal(await locator('grid-identity').innerText(), untimed);
  assert.equal(fragment(), explorerHash(untimed));
  assert.equal(await locator('grid-metrics').isVisible(), false);
  assert.equal(await locator('grid-cases').isVisible(), false);
  assert.equal(await locator('grid-frontier').isVisible(), false);
  await noOverflow(page);

  await locator('param-width').selectOption('64');
  assert.equal(fragment(), timedRoute);
  await locator('grid-frontier').click();
  assert.equal(fragment(), firstRoundRoute);
  assert.equal(await locator('pareto-point').inputValue(), timed);
  assert.match(await locator('pareto-count').innerText(), /^1 of 32/);
  await page.goBack();
  await locator('grid-identity').getByText(timed).waitFor();
  assert.equal(fragment(), timedRoute);

  await page.goto(new URL(compareRoute, base).href);
  await locator('pareto-count').getByText(/^1 of 3/).waitFor();
  assert.equal(await locator('pareto-point').inputValue(), 'l3');
  assert.equal(await locator('objectives').inputValue(), 'xy');
  assert.equal(await locator('frontier-only').isChecked(), true);
  assert.equal(await locator('pareto-link').getAttribute('href'), compareRoute);
  assert.match(await locator('point-metrics').innerText(), /Full comparator export \(outside this comparison\)/);
  await locator('pareto-method').locator('summary').click();
  assert.match(await locator('point-exact').innerText(), /32,692,943,039 ns[\s\S]*2,382,944 KiB[\s\S]*1,324,890 B/);
  await noOverflow(page);

  await page.goto(new URL(compareRoute.replace('design=l3', 'design=l0'), base).href);
  await locator('point-status').getByText(/^The requested design is outside this filter/).waitFor();
  await page.goto(new URL('#explorer?design=unknown', base).href);
  await locator('grid-note').getByText(/^This configuration link is unavailable/).waitFor();
}

async function textReading(browser) {
  const page = await browser.newPage({javaScriptEnabled: false});
  try {
    await page.goto(base.href);
    await page.getByText(/enters a cycle after exactly two updates/).waitFor();
    assert.match(await page.getByRole('link', {name: 'Read the proof'}).getAttribute('href'), /RING-WIDTHS\.md$/);
    assert.match(await page.getByRole('link', {name: 'results', exact: true}).getAttribute('href'), /RESULTS\.md$/);
    await page.keyboard.press('Tab');
    await page.keyboard.press('Enter');
    assert.equal(await page.locator(':focus').getAttribute('id'), 'lkwo-reading');
  } finally {
    await page.close();
  }
}

async function playPredecessor(page) {
  await goToGame(page, 'predecessor');
  const targets = ['011', '1111', '01010', '00001', '0011110'];
  const witnesses = ['001', '1010', null, null, '0001010'];
  for (let play = 0; play < 2; play++) {
    for (const [i, original] of targets.entries()) {
      const b = board(page);
      const target = rotate(original, play);
      await b.getByRole('img', { name: 'Target row ' + target }).waitFor();
      await button(b, 'Check my row').click();
      assert.match(await status(page).innerText(), /^At site/);
      await button(b, 'Hint').click();
      assert.ok((await status(page).innerText()).length > 20);
      if (witnesses[i] !== null) {
        await button(b, 'No predecessor').click();
        assert.match(await status(page).innerText(), /exists/);
        const word = i === 1 ? (play ? '1010' : '0101') : rotate(witnesses[i], play);
        for (let site = 0; site < word.length; site++) {
          if (word[site] === '1') await button(b, 'Site ' + site).click();
        }
        await b.getByRole('img', {name: 'Updated row ' + target}).waitFor();
        await button(b, 'Check my row').click();
        assert.match(await status(page).innerText(), i === 1 ? /2 indexed earlier rows/ : /Exactly one indexed earlier row/);
      } else {
        await button(b, 'No predecessor').click();
        assert.match(await status(page).innerText(), i === 2 ? /01010.*no edge labelled 0/ : /None closes.*32 earlier rows/);
      }
      await noOverflow(page);
      const expected = i === 4 ? 'Play again' : 'Next target';
      assert.equal(await page.locator(':focus').innerText(), expected);
      await button(b, expected).click();
    }
  }
}

async function playCancellation(page) {
  await goToGame(page, 'cancellation');
  // Independently worked examples. Indices 9, 4 and 8 have zero weight.
  const rounds = [
    { keep: [5], bad: 3, reason: /partner 6/, sum: '−1', full: '−1' },
    { keep: [7,9], bad: 5, reason: /partner 10/, sum: '−1', full: '−1' },
    { keep: [4,5,7,8], bad: 3, reason: /multiple of 3/, sum: '−2', full: '−2' },
    { keep: [2,3], bad: 4, reason: /multiple of 4/, sum: '−2', full: '−1' }
  ];
  const b = board(page);
  const index = n => b.getByRole('button', {name: new RegExp('^Index ' + n + ',')});
  const check = () => button(b, 'Check my window').click();
  for (const [i, round] of rounds.entries()) {
    await button(b, 'Hint').click();
    assert.match(await status(page).innerText(), /partner/);
    await index(round.bad).click();
    await check();
    assert.match(await status(page).innerText(), round.reason);
    await index(round.bad).click();
    for (const k of round.keep.slice(0, -1)) await index(k).click();
    await check();
    assert.match(await status(page).innerText(), /missing/);
    const last = round.keep.at(-1);
    if (last === 9 || last === 8) assert.equal(await index(last).getAttribute('aria-label'), 'Index ' + last + ', weight 0');
    await index(last).click();
    await check();
    const text = await status(page).innerText();
    assert.ok(text.includes('Its sum is ' + round.sum + '. The full sum is ' + round.full + '.'));
    if (i === 3) assert.match(text, /counterexample|fails to cancel/);
    await noOverflow(page);
    await button(b, i === 3 ? 'Play again' : 'Next round').click();
  }
  assert.equal(await index(5).getAttribute('aria-pressed'), 'false');
  assert.equal(await b.locator('.game-round').innerText(), 'Round 1 of 4');
}

async function playPareto(page) {
  await goToGame(page, 'pareto');
  const b = board(page);
  const choice = (role, name) => b.getByRole(role, {name: new RegExp('^' + name)});
  const check = () => button(b, 'Check choice').click();
  const uniform = choice('checkbox', 'Restrict support at every size');
  const reference = choice('checkbox', 'Reference');
  for (let play = 0; play < 2; play++) {
    for (let i = 0; i < 4; i++) {
      await check();
      assert.match(await status(page).innerText(), /Choose/);
      if (i === 0) {
        const baseline = choice('radio', 'Build a list');
        const direct = choice('radio', 'Traverse the lists');
        await (play ? baseline : direct).check();
        await check();
        assert.match(await status(page).innerText(), play ? /fewer instruction/ : /52,027 B/);
        await (play ? direct : baseline).check();
      } else if (i === 1) {
        await reference.check();
        await check();
        assert.match(await status(page).innerText(), /Reconsider Reference/);
        await reference.uncheck();
        await uniform.check();
      } else if (i === 2) {
        await uniform.check();
        await check();
        assert.match(await status(page).innerText(), /one more/);
        await reference.check();
      } else {
        const filter = choice('radio', 'Filter the odd tail');
        const induction = choice('radio', 'Build the odd tail');
        await (play ? induction : filter).check();
        await check();
        assert.match(await status(page).innerText(), play ? /204 KiB/ : /1,408,306 Ir/);
        await (play ? filter : induction).check();
      }
      await check();
      const result = await status(page).innerText();
      assert.match(result, /^Correct\./);
      if (i === 3 && !play) assert.match(result, /variation/);
      await noOverflow(page);
      await button(b, i === 3 ? 'Play again with different budgets' : 'Next round').click();
    }
  }
}

async function run(browser, viewport, mobile) {
  const page = await browser.newPage({viewport, isMobile: mobile, hasTouch: mobile, colorScheme: mobile ? 'dark' : 'light'});
  const errors = [];
  page.on('pageerror', error => errors.push(String(error)));
  page.on('response', response => {
    if (response.status() >= 400 && ['document','script','stylesheet','fetch'].includes(response.request().resourceType())) {
      errors.push(response.status() + ' ' + response.url());
    }
  });
  try {
    await navigation(page);
    await playPredecessor(page);
    await playCancellation(page);
    await playPareto(page);
    await evidenceNavigation(page);
    assert.deepEqual(errors, [], 'Page or asset errors');
    console.log(viewport.width + 'px ' + (mobile ? 'mobile' : 'desktop') + ' passed evidence links, navigation, 13 rounds, replay and layout');
  } finally {
    await page.close();
  }
}

(async () => {
  const browser = await chromium.launch({ channel: process.env.PLAYWRIGHT_CHANNEL || undefined });
  try {
    for (const [width, mobile] of [[1100, false], [320, true]]) {
      await run(browser, { width, height: 850 }, mobile);
    }
    await textReading(browser);
    console.log('Text links and skip navigation passed with JavaScript disabled');
  } finally {
    await browser.close();
  }
})().catch(error => { console.error(error); process.exitCode = 1; });
